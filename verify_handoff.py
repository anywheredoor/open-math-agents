#!/usr/bin/env python3
"""Rebuild and audit the pinned Collatz research snapshot."""

import argparse
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
UPSTREAM = "FormalConjectures.Wikipedia.CollatzConjecture"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([^\n]+)", re.MULTILINE)
THERMAL_QUERY = 'ObjC.import("Foundation"); $.NSProcessInfo.processInfo.thermalState'


def module_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def build_order():
    ordered, visited, visiting = [], set(), set()

    def walk(module):
        if module in visiting:
            raise RuntimeError(f"Import cycle at {module}")
        if module in visited:
            return
        visiting.add(module)
        source = ROOT / module_path(module)
        for line in IMPORT.findall(source.read_text(encoding="utf-8")):
            for dependency in line.split("--", 1)[0].split():
                if (ROOT / module_path(dependency)).is_file():
                    walk(dependency)
                elif dependency != UPSTREAM and not dependency.startswith(("Lean.", "Mathlib.")):
                    raise RuntimeError(f"Missing source for {dependency}")
        visiting.remove(module)
        visited.add(module)
        ordered.append(module)

    walk("ExactCollatz")
    return [UPSTREAM, *ordered]


def check_thermal():
    if sys.platform != "darwin":
        return
    state = subprocess.check_output(
        ["/usr/bin/osascript", "-l", "JavaScript", "-e", THERMAL_QUERY], text=True, timeout=3
    ).strip()
    if state != "0":
        raise RuntimeError("macOS thermal pressure is above nominal")


def compile_module(module, upstream, build, timeout):
    source_root = upstream if module == UPSTREAM else ROOT
    source = source_root / module_path(module)
    memory = 7000 if module in {UPSTREAM, "ExactCollatz"} else 1536
    command = [
        "lake", "env", "/bin/sh", "-c",
        'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"',
        "collatz-audit", str(build), "--threads=1", f"--memory={memory}", f"--root={source_root}",
    ]
    if module != "ExactCollatz":
        output = build / module_path(module).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        command += ["-o", str(output)]
    check_thermal()
    print(f"Checking {module}", flush=True)
    with subprocess.Popen(
        [*command, str(source)], cwd=upstream, start_new_session=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True,
    ) as process:
        deadline = time.monotonic() + timeout
        try:
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise RuntimeError(f"Lean timed out for {module}")
                try:
                    log, _ = process.communicate(timeout=min(remaining, 1))
                    break
                except subprocess.TimeoutExpired:
                    check_thermal()
        finally:
            if process.poll() is None:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.wait()
        print(log, end="")
        if process.returncode:
            raise RuntimeError(f"Lean failed for {module} with status {process.returncode}")
        return log


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path, nargs="?")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--timeout", type=float, default=30, help="Maximum seconds per Lean file")
    args = parser.parse_args()
    order = build_order()
    if args.plan:
        print("\n".join(order))
        return
    if args.formal_conjectures is None or args.timeout <= 0:
        parser.error("provide the Formal Conjectures checkout and a positive timeout")
    upstream = args.formal_conjectures.resolve(strict=True)
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=upstream, text=True).strip()
    if head != PIN:
        raise RuntimeError(f"Expected Formal Conjectures revision {PIN}, got {head}")
    build = ROOT / ".lean-build"
    for module in order:
        log = compile_module(module, upstream, build, args.timeout)
        if module == "ExactCollatz":
            axioms = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
            if not axioms or any(set(entry.replace(",", " ").split()) - ALLOWED_AXIOMS for entry in axioms):
                raise RuntimeError("Missing axiom output or unexpected axioms")
    print("Pinned Collatz research audit passed.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.SubprocessError) as exc:
        raise SystemExit(str(exc)) from exc
