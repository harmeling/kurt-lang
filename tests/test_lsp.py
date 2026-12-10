import json
import io
import os
import subprocess
import sys
import tempfile
import time
import threading
import unittest
import unittest.mock
from typing import IO, Any

import kurt.kurt as kurt

from tests.utils import PROJECT_ROOT


class Client:
    # a minimal LSP client for `kurt --lsp`
    def __init__(self, cwd: str) -> None:
        self.process = subprocess.Popen([sys.executable, str(PROJECT_ROOT / 'src' / 'kurt' / 'kurt.py'), '--lsp'],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd)
        stdin, stdout, stderr = self.process.stdin, self.process.stdout, self.process.stderr
        assert stdin is not None and stdout is not None and stderr is not None      # (the pipes asked for above)
        self.stdin: IO[bytes] = stdin
        self.stdout: IO[bytes] = stdout
        self.stderr: IO[bytes] = stderr
        self.next_id = 0

    def send(self, method: str, params: dict, request: bool = True) -> None:
        message = {'jsonrpc': '2.0', 'method': method, 'params': params}
        if request:
            self.next_id += 1
            message['id'] = self.next_id
        body = json.dumps(message).encode('utf-8')
        self.stdin.write(f'Content-Length: {len(body)}\r\n\r\n'.encode('ascii') + body)
        self.stdin.flush()

    def receive(self) -> dict:
        length = 0
        while True:
            line = self.stdout.readline().decode('ascii').strip()
            if not line:
                break
            if line.lower().startswith('content-length:'):
                length = int(line.split(':')[1])
        return json.loads(self.stdout.read(length))

    def request(self, method: str, params: dict) -> Any:       # (the JSON of the result)
        self.send(method, params)
        while True:
            message = self.receive()
            if message.get('id') == self.next_id:
                return message.get('result')

    def notification(self, method: str) -> dict:
        while True:
            message = self.receive()
            if message.get('method') == method:
                return message['params']

    def close(self) -> None:
        if self.process.poll() is None:
            self.process.kill()
        self.process.wait(timeout=10)
        self.stdin.close()
        self.stdout.close()
        self.stderr.close()


class TestLanguageServer(unittest.TestCase):
    def test_exit_without_shutdown_is_an_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            client = Client(tmp)
            try:
                client.request('initialize', {'processId': None, 'rootUri': None, 'capabilities': {}})
                client.send('exit', {}, request=False)
                self.assertEqual(client.process.wait(timeout=10), 1)
            finally:
                client.close()

    def test_hover_shows_what_a_line_printed(self):
        # `builtin`, `infix` without arguments, `cert 5`: their output doesn't fit into the reason
        # at the end of the line -- the hover shows it (wanted, 2026-10-13; before: nothing)
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, 'h.kurt')
            text = 'load propositional\nprop A, B\nuse A implies B\nuse A\nB\ncert 5\nbuiltin\ntheory\n'
            uri = 'file://' + path
            server = kurt.LanguageServer(io.BytesIO(), io.BytesIO())
            server.HOVER_OUTPUT_LINES = 10              # (`theory` of propositional.kurt has about 35)
            server.texts[uri], server.versions[uri] = text, 1
            server.check(uri)
            def hover(line):
                found = server.hover({'textDocument': {'uri': uri}, 'position': {'line': line, 'character': 0}})
                return found['contents']['value'] if found else None
            self.assertIn('; premise:   `A` (line 4)', hover(5) or '')
            self.assertIn('builtin not_ negation', hover(6) or '')
            theory = hover(7) or ''
            self.assertIn('"and-intro"', theory)
            self.assertIn('more lines', theory)                       # (long: only the first lines)
            self.assertLessEqual(theory.count('\n'), 10 + 5)
            self.assertIn('; by 3(4)', hover(4) or '')                      # (a step: its reason, as before)
            self.assertIn('**statement:** `A`, `B` are statements', hover(1) or '')   # (until 2026-10-14: nothing)

    def test_hover_says_what_a_declaration_does(self):
        # every line that isn't a comment has a hover (todo 32, 2026-10-14): a declaration, a toggle,
        # an inspection says what it does, with its own symbols
        with tempfile.TemporaryDirectory() as tmp:
            uri = 'file://' + os.path.join(tmp, 'd.kurt')
            text = ('var a, b\nconst pi    ; a comment\nnotation _++_ 50 50\nnotation _^^_ 75 74\narity f 2\nnotation g(_,_)\n'
                    'load number\ncalc on\ntex pi \\pi\n; only a comment\n')
            server = kurt.LanguageServer(io.BytesIO(), io.BytesIO())
            server.texts[uri], server.versions[uri] = text, 1
            server.check(uri)
            def hover(line):
                found = server.hover({'textDocument': {'uri': uri}, 'position': {'line': line, 'character': 0}})
                return found['contents']['value'] if found else None
            self.assertIn('`a`, `b` stand for anything', hover(0) or '')
            self.assertIn('**constants:** `pi`', hover(1) or '')
            self.assertIn('left-associative', hover(2) or '')
            self.assertIn('right-associative', hover(3) or '')
            self.assertIn('`f` takes 2 arguments', hover(4) or '')
            self.assertIn("`g(_,_)`", hover(5) or "")
            self.assertIn('**theory:**', hover(6) or '')                    # (a reason: as before)
            self.assertIn('**calculator on:**', hover(7) or '')
            self.assertIn('write `pi` as `\\pi`', hover(8) or '')
            self.assertIsNone(hover(9))                               # a comment: nothing

    def test_hover_on_a_mixfix_symbol(self):
        # the `:` and `→` of `f : A → B` are parts of set.kurt's mixfix `_:_→_`: the hover says so, where it is declared,
        # and how its `inline` reads it; elsewhere on the line, the line's hover alone (todo 73)
        with tempfile.TemporaryDirectory() as tmp:
            uri = 'file://' + os.path.join(tmp, 'm.kurt')
            text = 'load set\nconst f, A, B\nuse f : A → B\nnotation if_then_else_ 5\nprop total\nuse total\n'
            server = kurt.LanguageServer(io.BytesIO(), io.BytesIO())
            server.texts[uri], server.versions[uri] = text, 1
            server.check(uri)
            self.assertEqual(server.results[uri].errors, [])
            def hover(line, character):
                found = server.hover({'textDocument': {'uri': uri}, 'position': {'line': line, 'character': character}})
                return found['contents']['value'] if found else ''
            for character in (6, 10):                                   # `:` and `→`
                said = hover(2, character)
                self.assertTrue(said.startswith('**mixfix symbol** `_:_→_` (`notation _:_→_ 25 25`, set.kurt:'), said)
                self.assertIn('read as `f ∈ (map A B)`', said)
                self.assertIn('use f ∈ (map A B)', said)                # (the line's hover after it)
            self.assertNotIn('mixfix', hover(2, 4))                     # (on `f`)
            self.assertNotIn('mixfix', hover(5, 5))                     # (`total` is no `to`)
            declared = hover(3, 0)
            self.assertIn('**mixfix symbol** `if_then_else_`', declared)
            self.assertIn('`if a then b else c`', declared)

    def test_an_open_theory_of_kurt_stays_trusted(self):
        # clicking through the repository opened equality.kurt: every open file was an unsaved
        # text, never trusted, so its `builtin = equality` was refused -- and the error was shown
        # at line 14 of the file being checked, the line of equality.kurt (2026-10-13)
        theory = PROJECT_ROOT / 'src' / 'kurt' / 'theories' / 'equality.kurt'
        lesson = PROJECT_ROOT / 'tutorial' / '05-rewrite-with-equality.kurt'
        server = kurt.LanguageServer(io.BytesIO(), io.BytesIO())
        for path in (theory, lesson):
            server.texts[path.as_uri()], server.versions[path.as_uri()] = path.read_text(encoding='utf-8'), 1
        server.check(lesson.as_uri())
        self.assertEqual(server.results[lesson.as_uri()].errors, [])
        # edited and unsaved: not trusted -- the error at the `load` line, saying where and why
        server.texts[theory.as_uri()] += '\n; edited\n'
        server.writer = io.BytesIO()
        server.check(lesson.as_uri())
        body = server.writer.getvalue().decode('utf-8')
        diagnostics = json.loads(body[body.index('{'):])['params']['diagnostics']
        self.assertEqual(len(diagnostics), 1)
        load_line = lesson.read_text(encoding='utf-8').split('\n').index('load equality')
        self.assertEqual(diagnostics[0]['range']['start']['line'], load_line)
        self.assertTrue(diagnostics[0]['message'].startswith('in equality.kurt, line '))
        self.assertIn('unsaved in the editor', diagnostics[0]['message'])

    def test_the_text_of_a_theory_under_another_name(self):
        # the playground checks its editor's text as /play/proof.kurt: set.kurt opened there had its
        # `builtin` lines refused (2026-12-04) -- its text, word for word, is trusted as the theory
        text = (PROJECT_ROOT / 'src' / 'kurt' / 'theories' / 'set.kurt').read_text(encoding='utf-8')
        server = kurt.LanguageServer(io.BytesIO(), io.BytesIO())
        uri = 'file:///play/proof.kurt'
        server.texts[uri], server.versions[uri] = text, 1
        server.check(uri)
        self.assertEqual(server.results[uri].errors, [])
        server.texts[uri] = text + '\n; edited\n'          # changed: an ordinary file, its roles refused
        server.check(uri)
        self.assertTrue(any('setbrackets' in e['message'] for e in server.results[uri].errors))

    def test_heat_notifications_only_for_an_editor_that_asks(self):
        # `kurt/progress` (the line being checked) and `kurt/profile` (time and steps per line) for an editor that tints the
        # lines: the option `heat`; no other client gets them (plan step 10, slice 2)
        for heat in (False, True):
            with self.subTest(heat=heat), tempfile.TemporaryDirectory() as tmp:
                uri = 'file://' + os.path.join(tmp, 'proof.kurt')
                client = Client(tmp)
                try:
                    client.request('initialize', {'processId': None, 'rootUri': None, 'capabilities': {},
                                                  'initializationOptions': {'heat': heat}})
                    client.send('initialized', {}, request=False)
                    client.send('textDocument/didOpen', {'textDocument': {
                        'uri': uri, 'languageId': 'kurt', 'version': 1, 'text': 'load logic\nprop A, B\nuse A implies B\nuse A\nB\n'}}, request=False)
                    client.notification('textDocument/publishDiagnostics')
                    if heat:
                        profile = client.notification('kurt/profile')
                        self.assertEqual(profile['uri'], uri)
                        self.assertIn(5, [entry['line'] for entry in profile['lines']])
                        self.assertTrue(all({'line', 'seconds', 'steps'} <= set(entry) for entry in profile['lines']))
                finally:
                    client.close()

    def test_the_editor_can_cancel_a_check_that_runs(self):
        # `kurt/cancel` (the status menu of the VS Code extension) stops the check at its next step; the editor is told (`kurt/progress`)
        n = 10
        alts = [f'A{i}' for i in range(n - 1)]
        lines = ['load propositional', f'prop {", ".join(alts + ["G"])}', f'use {" or ".join(alts + [alts[-1]])}']
        lines += [f'use {a} implies G' for a in alts[:-1]] + ['G']          # (a false goal: a long search)
        with tempfile.TemporaryDirectory() as tmp:
            uri = 'file://' + os.path.join(tmp, 'proof.kurt')
            client = Client(tmp)
            try:
                client.request('initialize', {'processId': None, 'rootUri': None, 'capabilities': {},
                                              'initializationOptions': {'heat': True, 'budget': 0}})
                client.send('initialized', {}, request=False)
                client.send('textDocument/didOpen', {'textDocument': {
                    'uri': uri, 'languageId': 'kurt', 'version': 1, 'text': '\n'.join(lines) + '\n'}}, request=False)
                started = time.monotonic()
                while True:                                  # (the check has begun: its first progress)
                    message = client.receive()
                    if message.get('method') == 'kurt/progress' and message['params']['line'] >= len(lines):
                        break
                client.send('kurt/cancel', {'uri': uri}, request=False)
                while True:
                    message = client.receive()
                    if message.get('method') == 'kurt/progress' and message['params'].get('cancelled'):
                        break
                self.assertLess(time.monotonic() - started, 60)
            finally:
                client.close()

    def test_protocol_position_and_uri_conversions(self):
        self.assertEqual(kurt.lsp_uri_path('file:///tmp/a%20b.kurt'), '/tmp/a b.kurt')
        self.assertEqual(kurt.lsp_uri_path('file://localhost/tmp/a.kurt'), '/tmp/a.kurt')
        self.assertEqual(kurt.lsp_uri_path('file:///C:/work/a.kurt'), 'C:/work/a.kurt')
        self.assertEqual(kurt.lsp_uri_path('untitled:test'), 'untitled:test')
        self.assertEqual(kurt.lsp_python_to_utf16('x😀y', 2), 3)
        self.assertEqual(kurt.lsp_utf16_to_python('x😀y', 3), 2)

    def test_initialization_options_and_close(self):
        with tempfile.TemporaryDirectory() as tmp:
            theories = os.path.join(tmp, 'theories')
            document = os.path.join(tmp, 'document')
            os.mkdir(theories)
            os.mkdir(document)
            with open(os.path.join(theories, 'extra.kurt'), 'w', encoding='utf-8') as stream:
                stream.write('prop Extra\nuse Extra "given"\n')
            uri = 'file://' + os.path.join(document, 'proof.kurt')
            client = Client(tmp)
            try:
                initialized = client.request('initialize', {
                    'processId': None,
                    'rootUri': None,
                    'capabilities': {},
                    'initializationOptions': {
                        'theoryPaths': [theories],
                        'checkOnType': True,
                        'checkOnChangeDelay': 0.05,
                    },
                })
                self.assertEqual(initialized['serverInfo']['name'], 'kurt')
                client.send('initialized', {}, request=False)
                text = 'load extra\nExtra\n'
                client.send('textDocument/didOpen', {'textDocument': {
                    'uri': uri, 'languageId': 'kurt', 'version': 1, 'text': text,
                }}, request=False)
                opened = client.notification('textDocument/publishDiagnostics')
                self.assertEqual(opened['version'], 1)
                self.assertEqual(opened['diagnostics'], [])

                # Type checking is debounced, versioned, and uses UTF-16 diagnostic columns.
                bad = 'load extra\n😀 Extra and Missing\n'
                client.send('textDocument/didChange', {
                    'textDocument': {'uri': uri, 'version': 2},
                    'contentChanges': [{'text': bad}],
                }, request=False)
                changed = client.notification('textDocument/publishDiagnostics')
                self.assertEqual(changed['version'], 2)
                self.assertEqual(changed['diagnostics'][0]['range']['end']['character'],
                                 len('😀 Extra and Missing'.encode('utf-16-le')) // 2)

                client.send('textDocument/didClose', {'textDocument': {'uri': uri}}, request=False)
                closed = client.notification('textDocument/publishDiagnostics')
                self.assertEqual(closed, {'uri': uri, 'diagnostics': [], 'version': 2})
                client.request('shutdown', {})
                client.send('exit', {}, request=False)
                self.assertEqual(client.process.wait(timeout=10), 0)
            finally:
                client.close()

    def test_unsaved_dependency_overlay_and_local_strictness(self):
        with tempfile.TemporaryDirectory() as tmp:
            dependency = os.path.join(tmp, 'dep.kurt')
            main = os.path.join(tmp, 'main.kurt')
            with open(dependency, 'w', encoding='utf-8') as stream:
                stream.write('prop DiskVersion\nuse DiskVersion "saved"\n')
            dependency_uri = 'file://' + dependency
            main_uri = 'file://' + main

            output = io.BytesIO()
            server = kurt.LanguageServer(io.BytesIO(), output)
            server.texts[dependency_uri] = 'prop EditorVersion\nuse EditorVersion "unsaved"\n'
            server.versions[dependency_uri] = 4
            server.texts[main_uri] = 'load dep\nEditorVersion\n'
            server.versions[main_uri] = 7
            server.check(main_uri)
            self.assertTrue(server.results[main_uri].ok, server.results[main_uri].error)

            # A document sibling is a source file, not a trusted `-p` theory. Strict checks may
            # search it, but must reject an unproved `use` in it.
            server.strict = True
            server.texts.pop(dependency_uri)
            server.versions.pop(dependency_uri)
            server.texts[main_uri] = 'load dep\nDiskVersion\n'
            server.versions[main_uri] = 8
            server.check(main_uri)
            self.assertFalse(server.results[main_uri].ok)
            self.assertIn('not allowed with `--strict`', server.results[main_uri].error or '')

            # Explicit extra paths are trusted only for files read from disk. Editing one makes
            # that in-memory text untrusted until it is saved.
            trusted = os.path.join(tmp, 'trusted')
            os.mkdir(trusted)
            trusted_dependency = os.path.join(trusted, 'teacher.kurt')
            with open(trusted_dependency, 'w', encoding='utf-8') as stream:
                stream.write('prop SavedAxiom\nuse SavedAxiom "teacher"\n')
            trusted_uri = 'file://' + trusted_dependency
            server.extra_paths = (trusted,)
            server.texts[trusted_uri] = 'prop UnsavedAxiom\nuse UnsavedAxiom "editing"\n'
            server.versions[trusted_uri] = 1
            server.texts[main_uri] = 'load teacher\nUnsavedAxiom\n'
            server.versions[main_uri] = 9
            server.check(main_uri)
            self.assertFalse(server.results[main_uri].ok)
            self.assertIn('not allowed with `--strict`', server.results[main_uri].error or '')

    def test_superseded_check_cannot_publish_or_replace_newer_result(self):
        uri = 'file:///tmp/proof.kurt'
        output = io.BytesIO()
        server = kurt.LanguageServer(io.BytesIO(), output)
        server.texts[uri] = 'old'
        server.versions[uri] = 1
        started = threading.Event()
        release = threading.Event()

        class ControlledSession:
            def check_text(self, text, name, **options):
                if text == 'old':
                    started.set()
                    release.wait(timeout=10)
                return kurt.CheckResult(text == 'new', '', None if text == 'new' else 'old error')

        # (`cancel`: the check of a stale text stops, tests/test_budgets.py)
        patcher = unittest.mock.patch.object(server, 'session_for', lambda ignored_uri, **options: ControlledSession())
        patcher.start()
        self.addCleanup(patcher.stop)
        old = threading.Thread(target=server.check, args=(uri, 1))
        old.start()
        self.assertTrue(started.wait(timeout=10))
        with server.state_lock:
            server.texts[uri] = 'new'
            server.versions[uri] = 2
        release.set()
        old.join(timeout=10)
        self.assertFalse(old.is_alive())
        self.assertNotIn(uri, server.results)
        self.assertEqual(output.getvalue(), b'')

        server.check(uri, 2)
        self.assertTrue(server.results[uri].ok)

    def test_sibling_load_precedes_the_server_working_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            launch = os.path.join(tmp, 'launch')
            document = os.path.join(tmp, 'document')
            os.mkdir(launch)
            os.mkdir(document)
            def write(folder, name, text):
                path = os.path.join(folder, name)
                with open(path, 'w', encoding='utf-8') as stream:
                    stream.write(text)
                return path
            write(launch, 'dep.kurt', 'prop P\nuse P "given"\n')
            write(document, 'dep.kurt', 'prop P\nP "given"\n')
            text = 'load dep\nP\n'
            path = write(document, 'main.kurt', text)
            uri = 'file://' + path
            before = os.getcwd()
            try:
                os.chdir(launch)
                server = kurt.LanguageServer(io.BytesIO(), io.BytesIO())
                server.texts[uri] = text
                server.check(uri)
                self.assertFalse(server.results[uri].ok)
                self.assertEqual(server.results[uri].error, kurt.check_file(path).error)
                # Completion must use the same sibling source, not the launch directory's P.
                write(document, 'dep.kurt', 'prop DocumentFact\nuse DocumentFact "given"\n')
                server.texts[uri] = 'load dep\nDoc'
                items = server.completion({'textDocument': {'uri': uri},
                                           'position': {'line': 1, 'character': 3}})
                self.assertIn('DocumentFact', [item['label'] for item in items])
            finally:
                os.chdir(before)

    def test_a_loaded_theory_is_checked_once_not_on_each_change(self):
        # (each check used to start a new session, which checked `load natural` again: seconds per keystroke)
        with tempfile.TemporaryDirectory() as tmp:
            def write(name, text):
                with open(os.path.join(tmp, name), 'w', encoding='utf-8') as stream:
                    stream.write(text)
            write('dep.kurt', 'prop P\nuse P "given"\n')
            uri, dep_uri = 'file://' + os.path.join(tmp, 'main.kurt'), 'file://' + os.path.join(tmp, 'dep.kurt')
            checked = []
            original = kurt.checked_exports_now
            def counting(fname, *args):
                checked.append(os.path.basename(fname))
                return original(fname, *args)
            server = kurt.LanguageServer(io.BytesIO(), io.BytesIO())
            with unittest.mock.patch.object(kurt, 'checked_exports_now', counting):
                for n, text in enumerate(('load dep\nP\n', 'load dep\nP\nP\n', 'load dep\nP\nP and P\n')):
                    server.texts[uri], server.versions[uri] = text, n
                    server.check(uri)
                self.assertEqual(checked.count('dep.kurt'), 1)
                self.assertTrue(server.results[uri].ok)
                # a change of the theory (open in the editor too) is seen at once
                server.texts[dep_uri] = 'prop P\n'
                server.versions[uri] = 3
                server.check(uri)
                self.assertEqual(checked.count('dep.kurt'), 2)
                self.assertFalse(server.results[uri].ok)

    def test_a_proof_closed_without_qed_says_so_at_its_last_line(self):
        # (the end of the file, or a dedent, closes the proof: a derived line after its last one)
        for text in ('load propositional\nprop A, B, C\nuse A\nuse A implies B\nshow B or C\nproof\n    B\n',
                     'load propositional\nprop A, B, C\nuse A\nuse A implies B\nshow B or C\nproof\n    B\nA\n'):
            result = kurt.check_text(text, name='closing.kurt')
            self.assertTrue(result.ok, result.error)
            self.assertIn('; 7a by or-intro(7)', result.output)
            server = kurt.LanguageServer(io.BytesIO(), io.BytesIO())
            with tempfile.TemporaryDirectory() as tmp:     # (not /tmp itself: a `/tmp/propositional.kurt` of anyone would be loaded)
                uri = 'file://' + os.path.join(tmp, 'closing.kurt')
                server.texts[uri] = text
                server.check(uri)
            hints = server.inlay_hints({'textDocument': {'uri': uri},
                                        'range': {'start': {'line': 0, 'character': 0}, 'end': {'line': 10, 'character': 0}}})
            labels = {h['position']['line']: h['label'] for h in hints}
            self.assertEqual(labels[6], '  ; by 4(3); qed 7a by or-intro(7)')

    def test_the_protocol(self):
        with tempfile.TemporaryDirectory() as tmp:
            uri = 'file://' + os.path.join(tmp, 'proof.kurt')
            client = Client(tmp)
            try:
                capabilities = client.request('initialize', {'processId': None, 'rootUri': None, 'capabilities': {}})['capabilities']
                self.assertTrue(capabilities['hoverProvider'] and capabilities['inlayHintProvider'])
                client.send('initialized', {}, request=False)
                # an error: a diagnostic at its line
                bad = 'load propositional\nprop A, B\nuse A\nB\n'
                client.send('textDocument/didOpen', {'textDocument': {'uri': uri, 'languageId': 'kurt', 'version': 1, 'text': bad}}, request=False)
                diagnostics = client.notification('textDocument/publishDiagnostics')['diagnostics']
                self.assertEqual(diagnostics[0]['range']['start']['line'], 3)
                self.assertIn('can not derive', diagnostics[0]['message'])
                self.assertEqual(diagnostics[0]['data']['failure']['kind'], 'not-derived')
                # fixed and saved: no diagnostics, the reasons as inlay hints and on hover
                good = 'load propositional\nprop A, B\nuse A\nuse A implies B\nB\n'
                client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2}, 'contentChanges': [{'text': good}]}, request=False)
                client.send('textDocument/didSave', {'textDocument': {'uri': uri}}, request=False)
                self.assertEqual(client.notification('textDocument/publishDiagnostics')['diagnostics'], [])
                hints = client.request('textDocument/inlayHint', {'textDocument': {'uri': uri},
                                       'range': {'start': {'line': 0, 'character': 0}, 'end': {'line': 10, 'character': 0}}})
                self.assertIn({'line': 4, 'character': 1}, [h['position'] for h in hints])
                labels = ' '.join(h['label'] for h in hints)
                self.assertIn('; by 4(3)', labels)                 # (the number is the line's own: left out)
                self.assertNotIn('5 by 4(3)', labels)
                hover = client.request('textDocument/hover', {'textDocument': {'uri': uri}, 'position': {'line': 4, 'character': 0}})
                self.assertIn('; by 4(3)', hover['contents']['value'])
                # ... with the certificate, whose places are links to the lines
                self.assertIn('**premise:**', hover['contents']['value'])
                self.assertRegex(hover['contents']['value'], r'\[line 3\]\(file://[^)]*#L3\)')
                # a line without a certificate says what it is
                axiom = client.request('textDocument/hover', {'textDocument': {'uri': uri}, 'position': {'line': 2, 'character': 0}})
                self.assertIn('**axiom:**', axiom['contents']['value'])
                # completion with the state at the cursor: in a proof, its goal
                text = 'load propositional\nprop A, B\nuse A\nshow A or B\nproof\n    \n'
                client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 3}, 'contentChanges': [{'text': text}]}, request=False)
                items = client.request('textDocument/completion', {'textDocument': {'uri': uri}, 'position': {'line': 5, 'character': 4}})
                self.assertIn('A or B', [i['label'] for i in items])
                items = client.request('textDocument/completion', {'textDocument': {'uri': uri}, 'position': {'line': 0, 'character': 7}})
                self.assertEqual([i['label'] for i in items], ['propositional'])      # after `load pr`: the theory
                client.request('shutdown', {})
                client.send('exit', {}, request=False)
                self.assertEqual(client.process.wait(timeout=10), 0)
            finally:
                client.close()


    def test_a_cancelled_request_and_an_edit_stop_a_running_check(self):
        # todo 51: a reader thread takes `$/cancelRequest` and `didChange` while a check runs (an 8 s search,
        # tests/test_budgets.py): the check of the cancelled request, or of the text that was edited, stops at its next step
        from tests.test_budgets import SLOW, PROOF
        with tempfile.TemporaryDirectory() as tmp:
            uri = 'file://' + os.path.join(tmp, 'proof.kurt')
            client = Client(tmp)
            try:
                client.request('initialize', {'processId': None, 'rootUri': None, 'capabilities': {}})
                client.send('initialized', {}, request=False)
                client.send('textDocument/didOpen', {'textDocument': {'uri': uri, 'languageId': 'kurt', 'version': 1, 'text': PROOF}}, request=False)
                client.notification('textDocument/publishDiagnostics')
                # (1) a request is cancelled: answered with `RequestCancelled`, long before the search ends
                client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2}, 'contentChanges': [{'text': SLOW}]}, request=False)
                started = time.monotonic()
                client.send('kurt/check', {'textDocument': {'uri': uri}})
                request = client.next_id
                time.sleep(1.0)
                client.send('$/cancelRequest', {'id': request}, request=False)
                while True:
                    message = client.receive()
                    if message.get('id') == request:
                        break
                self.assertEqual(message['error']['code'], -32800)
                self.assertLess(time.monotonic() - started, 6.0)
                # (2) an edit arrives while a check runs: the old text's check stops, the new one is answered
                client.send('kurt/check', {'textDocument': {'uri': uri}})
                request = client.next_id
                time.sleep(1.0)
                started = time.monotonic()
                client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 3}, 'contentChanges': [{'text': PROOF}]}, request=False)
                while True:
                    message = client.receive()
                    if message.get('id') == request:
                        break
                self.assertLess(time.monotonic() - started, 6.0)
                client.close()
            finally:
                client.close()



if __name__ == '__main__':
    unittest.main()
