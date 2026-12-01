#!/usr/bin/env python3
"""Run a single bounded Lean check while macOS reports nominal thermals."""

import fcntl
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent
FORMAL_CONJECTURES = ROOT.parent / ".lean-tools" / "formal-conjectures"
TOOLCHAIN = ROOT.parent / ".lean-tools" / "elan" / "toolchains" / "leanprover--lean4---v4.33.1"
BUILD = ROOT / ".lean-build"
UPSTREAM_MODULE = Path("FormalConjectures/Wikipedia/CollatzConjecture.lean")
THERMAL_QUERY = 'ObjC.import("Foundation"); $.NSProcessInfo.processInfo.thermalState'
TIME_LIMIT_SECONDS = 30


def thermal_state(timeout=3):
    try:
        result = subprocess.run(
            ["/usr/bin/osascript", "-l", "JavaScript", "-e", THERMAL_QUERY],
            capture_output=True,
            text=True,
            check=True,
            timeout=timeout,
        )
        return {"0": "nominal", "1": "fair", "2": "serious", "3": "critical"}.get(
            result.stdout.strip(), "unavailable"
        )
    except (OSError, subprocess.SubprocessError):
        return "unavailable"


def check(source, module_root=ROOT, output=None):
    state = thermal_state()
    if state != "nominal":
        print(f"Lean check deferred. macOS thermal state is {state}.", file=sys.stderr)
        return 75

    env = os.environ.copy()
    env["PATH"] = str(TOOLCHAIN / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    heavy_import = module_root == FORMAL_CONJECTURES or (
        "import FormalConjectures.Wikipedia.CollatzConjecture"
        in source.read_text(encoding="utf-8").splitlines()
    )
    memory_limit = 7000 if heavy_import else 1536
    command = [
        str(TOOLCHAIN / "bin" / "lake"), "env", "/bin/sh", "-c",
        'collatz_lean_build=$1\nshift\nexport LEAN_PATH="$collatz_lean_build:$LEAN_PATH"\nexec "$@"',
        "collatz-lean", str(BUILD), str(TOOLCHAIN / "bin" / "lean"),
        "--threads=1", f"--memory={memory_limit}", f"--root={module_root}",
    ]
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        command.extend(["-o", str(output)])
    command.append(str(source))
    worker = subprocess.Popen(command, cwd=FORMAL_CONJECTURES, env=env, start_new_session=True)
    deadline = time.monotonic() + TIME_LIMIT_SECONDS
    try:
        while (remaining := deadline - time.monotonic()) > 0:
            try:
                return worker.wait(timeout=min(1, remaining))
            except subprocess.TimeoutExpired:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    break
                state = thermal_state(timeout=min(3, remaining))
                if state != "nominal":
                    print(f"Lean check stopped. macOS thermal state is {state}.", file=sys.stderr)
                    return 75
        print(f"Lean check stopped after {TIME_LIMIT_SECONDS} seconds.", file=sys.stderr)
        return 124
    finally:
        if worker.poll() is None:
            try:
                os.killpg(worker.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            worker.wait()


def main():
    arguments = sys.argv[1:]
    output = None
    module_root = ROOT
    if arguments == ["--prepare-target"]:
        module_root = FORMAL_CONJECTURES
        source = module_root / UPSTREAM_MODULE
        output = BUILD / UPSTREAM_MODULE.with_suffix(".olean")
    else:
        compile_module = len(arguments) == 2 and arguments[0] == "--compile"
        if len(arguments) != 1 and not compile_module:
            raise SystemExit("usage: python3 check_lean.py [--compile] FILE.lean | --prepare-target")
        source = Path(arguments[-1]).resolve(strict=True)
        if not source.is_relative_to(ROOT) or source.suffix != ".lean":
            raise SystemExit("Provide a Lean source file in the Collatz workspace.")
        if compile_module:
            output = BUILD / source.relative_to(ROOT).with_suffix(".olean")
    with (ROOT / ".lean-check.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("A Collatz Lean check is already running.", file=sys.stderr)
            return 75
        return check(source, module_root, output)


if __name__ == "__main__":
    sys.exit(main())
