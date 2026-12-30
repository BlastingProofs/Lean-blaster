"""Exercise Keel protocol failures through the public Lean command."""

import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
RESIDUAL = "∀ (x y : Int), x ≤ y → x - 1 < y"
FAKE_KEEL = '''#!/usr/bin/env python3
import json
import os
import sys


def record(entry):
    with open(os.environ["BLASTER_TEST_KEEL_EVENTS"], "a", encoding="utf-8") as log:
        log.write(json.dumps(entry) + "\\n")


def respond(message):
    print(message, flush=True)


mode = os.environ["BLASTER_TEST_KEEL_MODE"]
if "--version" in sys.argv[1:]:
    record("version")
    respond("Keel 2.00" if mode == "old-version" else "Keel 2.01")
    sys.exit(0)

interactive = "--interactive" in sys.argv[1:]
record("start")
chunks = []
depth = 0
first_command = True
checked = False
for line in sys.stdin:
    # This fixture uses only arithmetic SMT-LIB without string literals.
    chunks.append(line)
    depth += line.count("(") - line.count(")")
    if depth:
        continue
    command = "".join(chunks).strip()
    chunks.clear()
    if not command:
        continue
    record(command)
    if first_command:
        first_command = False
        if mode == "error-ack":
            respond('(error "rejected command")')
            continue
        if mode == "unsupported-ack":
            respond("unsupported")
            continue
    if command == "(check-sat)":
        checked = True
        if mode == "eof":
            print("unsat", file=sys.stderr, flush=True)
            sys.exit(0)
        if mode == "hang":
            sys.stdin.read()
            sys.exit(0)
        respond({"unknown": "unknown", "malformed": "undecided",
                 "model-error": "sat"}.get(mode, "unsat"))
    elif mode == "model-error" and command.startswith(("(eval ", "(get-")):
        respond('( ; model response\\n error\\n "no model value")')
    elif command == "(exit)":
        if mode == "late-error":
            respond('(error "rejected exit")')
        break
    elif interactive:
        respond("success")

if mode == "failed-exit" and checked:
    sys.exit(7)
'''


class KeelBackendTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="blaster-keel-")
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)
        self.events = self.directory / "events.jsonl"
        self.forbidden = self.directory / "attempted"
        for name in ("wsl", "z3"):
            blocked = self.directory / name
            blocked.write_text('#!/bin/sh\necho invoked >> "$BLASTER_FORBIDDEN"\nexit 99\n')
            blocked.chmod(0o755)
        self.binary = self.directory / "fake keel"
        self.binary.write_text(FAKE_KEEL, encoding="utf-8")
        self.binary.chmod(0o755)

    def run_blaster(self, mode, options="", binary=None):
        self.events.unlink(missing_ok=True)
        source = self.directory / "Case.lean"
        source.write_text(
            f"import Blaster\n\n#blaster {options} [{RESIDUAL}]\n",
            encoding="utf-8",
        )
        env = dict(os.environ, KEEL_CMD=str(binary or self.binary),
                   BLASTER_TEST_KEEL_MODE=mode, BLASTER_TEST_KEEL_EVENTS=str(self.events),
                   BLASTER_PARITY_SOLVER="z3", BLASTER_FORBIDDEN=str(self.forbidden),
                   PATH=str(self.directory) + os.pathsep + os.environ["PATH"])
        with subprocess.Popen(
            ["lake", "lean", str(source)], cwd=ROOT, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            encoding="utf-8", start_new_session=True,
        ) as process:
            try:
                output, _ = process.communicate(timeout=15)
            except subprocess.TimeoutExpired:
                # Clean up a faulty Lean adapter and its solver together.
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                output, _ = process.communicate(timeout=5)
                self.fail(f"#blaster exceeded its test deadline:\n{output}")
        events = []
        if self.events.exists():
            with self.events.open(encoding="utf-8") as log:
                events = [json.loads(line) for line in log]
        self.assertFalse(self.forbidden.exists(), "unexpected second solver invocation")
        return process.returncode, output, events

    def assert_no_verdict(self, output):
        self.assertNotIn("✅ Valid", output)
        self.assertNotIn("Unexpected Valid", output)
        self.assertNotIn("Falsified", output)

    def test_default_and_legacy_spelling_use_exactly_the_same_wire(self):
        # Even old defaults from a comparison environment cannot switch solvers.
        streams = []
        for options in ("", "(solver: keel) (random-seed: 17)", "(random-seed: 1000)"):
            code, output, events = self.run_blaster("unknown", options + " (solve-result: 2)")
            self.assertEqual(code, 0, output)
            self.assertIn("✅ Expected Undetermined", output)
            self.assertEqual(events[:2], ["version", "start"])
            self.assertEqual([x for x in events if x.startswith("(set-option ")], [
                "(set-option :print-success true)",
                "(set-option :produce-models true)",
                "(set-option :timeout 24000)",
            ])
            self.assertIn("(check-sat)", events)
            self.assertFalse(any("seed" in x or "set-simplifier" in x for x in events))
            streams.append(events)
        self.assertEqual(streams[0], streams[1])
        self.assertEqual(streams[0], streams[2])

    def test_removed_and_unknown_solvers_fail_before_startup(self):
        for name in ("z3", "other"):
            with self.subTest(solver=name):
                code, output, events = self.run_blaster("unused", f"(solver: {name})")
                self.assertNotEqual(code, 0, output)
                self.assertIn("Blaster requires Keel", output)
                self.assert_no_verdict(output)
                self.assertEqual(events, [])

    def test_missing_executable(self):
        missing = self.directory / "missing keel"
        code, output, events = self.run_blaster("unused", binary=missing)
        self.assertNotEqual(code, 0, output)
        self.assertRegex(output, r"Could not start Keel|Unsupported Keel executable")
        self.assertIn(str(missing), output)
        self.assert_no_verdict(output)
        self.assertEqual(events, [])

    def test_unsupported_version(self):
        code, output, events = self.run_blaster("old-version")
        self.assertNotEqual(code, 0, output)
        self.assertIn("Unsupported Keel executable", output)
        self.assert_no_verdict(output)
        self.assertEqual(events, ["version"])

    def test_failed_ack_stops_before_check(self):
        for mode in ("error-ack", "unsupported-ack"):
            with self.subTest(mode=mode):
                code, output, events = self.run_blaster(mode)
                self.assertNotEqual(code, 0, output)
                self.assert_no_verdict(output)
                self.assertIn("rejected a command", output)
                self.assertEqual(events[:2], ["version", "start"])
                self.assertTrue(any(event.startswith("(") for event in events), events)
                self.assertNotIn("(check-sat)", events)

    def test_eof_and_unrecognized_status(self):
        for mode, diagnostic in (("eof", "unexpected EOF"),
                                 ("malformed", "Unexpected check-sat result")):
            with self.subTest(mode=mode):
                code, output, events = self.run_blaster(mode)
                self.assertNotEqual(code, 0, output)
                self.assertIn(diagnostic, output)
                self.assert_no_verdict(output)
                self.assertIn("(check-sat)", events)

    def test_hard_deadline(self):
        code, output, events = self.run_blaster("hang", "(timeout: 1)")
        self.assertNotEqual(code, 0, output)
        self.assertIn("timed out while reading check-sat", output)
        self.assert_no_verdict(output)
        self.assertIn("(check-sat)", events)

    def test_failed_exit_invalidates_a_status(self):
        code, output, events = self.run_blaster("failed-exit")
        self.assertNotEqual(code, 0, output)
        self.assertIn("exited with code 7", output)
        self.assert_no_verdict(output)
        self.assertIn("(check-sat)", events)

    def test_trailing_error_invalidates_a_status(self):
        code, output, events = self.run_blaster("late-error")
        self.assertNotEqual(code, 0, output)
        self.assertIn("unexpected output after (exit)", output)
        self.assertIn("rejected exit", output)
        self.assert_no_verdict(output)
        self.assertIn("(exit)", events)

    def test_multiline_error_rejects_counterexample(self):
        code, output, events = self.run_blaster("model-error", "(solve-result: 1)")
        self.assertNotEqual(code, 0, output)
        self.assertIn("SMT solver rejected a command", output)
        self.assertIn("no model value", output)
        self.assert_no_verdict(output)
        self.assertIn("(check-sat)", events)

    def test_optimizer_and_dump_modes_do_not_start_keel(self):
        for mode in ("(only-optimize: 1)", "(only-smt-lib: 1) (dump-smt-lib: 1)"):
            with self.subTest(mode=mode):
                code, output, events = self.run_blaster("unused", mode)
                self.assertEqual(code, 0, output)
                self.assertEqual(events, [])
                self.assertIn("Undetermined", output)
                self.assert_no_verdict(output)

    def test_unknown_is_undetermined(self):
        code, output, events = self.run_blaster("unknown", "(solve-result: 2)")
        self.assertEqual(code, 0, output)
        self.assertIn("✅ Expected Undetermined", output)
        self.assert_no_verdict(output)
        self.assertIn("(check-sat)", events)


if __name__ == "__main__":
    unittest.main()
