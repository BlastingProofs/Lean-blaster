"""Run the real solver suite in a fresh checkout after 'lake build Blaster'."""
import collections
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(args, env, timeout):
    with subprocess.Popen(args, cwd=ROOT, env=env, start_new_session=True) as child:
        try:
            status = child.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGKILL)
            child.wait()
            raise
        if status:
            raise subprocess.CalledProcessError(status, args)


def check_trace(events):
    if not events.exists():
        raise RuntimeError("No validation events. Run this check with fresh test build outputs.")
    answers = collections.Counter()
    scopes = set()
    commands = 0
    active = collections.Counter()
    with events.open(encoding="utf-8") as rows:
        for record in map(json.loads, rows):
            phase, value = record["phase"], record["data"]
            if record["backend"] != "keel" or phase == "rejected":
                raise RuntimeError("Unexpected solver or rejected input")
            # Each module is compiled in its own Lean process. Tactics run
            # inside term elaboration and do not use the command scheduler.
            if record["scope"] in {"blaster", "bmc", "kind"}:
                module = record["module"]
                active[module] += (phase == "command_start") - (phase == "command")
                if not 0 <= active[module] <= 4:
                    raise RuntimeError(f"Unexpected concurrent command count in {module}")
            if phase == "solver":
                if value not in {"sat", "unsat", "unknown"}:
                    raise RuntimeError(f"Bad response at {record['module']}:{record['line']}")
                answers[value] += 1
                scopes.add(record["scope"])
            if phase == "outcome" and record["scope"] == "blaster" and value != record["expected"]:
                raise RuntimeError(f"Unexpected result at {record['module']}:{record['line']}")
            if phase in {"outcome", "tactic_result"}:
                if value in {"unknown", "undetermined"} and record["expected"] != "unknown":
                    raise RuntimeError(f"Unexpected unknown at {record['module']}:{record['line']}")
            if phase == "command":
                commands += 1
    if any(active.values()):
        raise RuntimeError("Unfinished asynchronous commands")
    if not {"blaster", "tactic", "bmc", "kind"} <= scopes or not all(answers[k] for k in ("sat", "unsat")):
        raise RuntimeError("Incomplete real solver coverage")
    print(f"Keel integration: {commands} calls, {dict(answers)}", flush=True)


def main():
    solver = shutil.which(os.environ.get("KEEL_CMD", "keel"))
    if not solver:
        raise SystemExit("Set KEEL_CMD to a working Keel executable.")
    with tempfile.TemporaryDirectory(prefix="blaster-check-") as directory:
        work = Path(directory)
        forbidden = work / "forbidden"
        for name in ("z3", "wsl"):
            path = work / name
            path.write_text('#!/bin/sh\necho invoked >> "$BLASTER_FORBIDDEN"\nexit 99\n')
            path.chmod(0o755)
        env = dict(os.environ, KEEL_CMD=str(Path(solver).resolve()),
                   BLASTER_FORBIDDEN=str(forbidden), PATH=directory + os.pathsep + os.environ["PATH"])
        env.pop("BLASTER_PARITY_SOLVER", None)
        env.pop("BLASTER_PARITY_EVENTS", None)
        run(["lake", "lean", "Examples/Keel.lean"], env, 90)
        events = work / "suite.jsonl"
        run(["lake", "test"], dict(env, BLASTER_PARITY_EVENTS=str(events)), 2100)
        check_trace(events)
        for file in sorted((ROOT / "scripts/tests").glob("*.lean")):
            run(["lake", "lean", str(file)], env, 90)
        for name in ("test_keel_backend.py", "test_smt_numerals.py"):
            run(["python3", "-B", "scripts/tests/" + name, "-v"], env, 180)
        if forbidden.exists():
            raise RuntimeError("Another backend was invoked")
        print("Keel runtime checks passed without a secondary solver.")


if __name__ == "__main__":
    main()
