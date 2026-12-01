#!/usr/bin/env python3
"""Check moderate Collatz tail columns in separate, bounded Lean processes."""

import argparse
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CERTIFICATES = ROOT / "RoundedModerateTailCert"
CACHE = ROOT / ".lean-build" / CERTIFICATES.name
SIZE = 194


def write_and_check(name, content, dependencies=()):
    source = CERTIFICATES / f"{name}.lean"
    cached = CACHE / f"{name}.olean"
    unchanged = source.is_file() and source.read_text(encoding="utf-8") == content
    inputs = (source, CACHE.parent / "RoundedModerateTailCheck.olean", *dependencies)
    if unchanged and cached.is_file() and cached.stat().st_mtime_ns >= max(
        dependency.stat().st_mtime_ns for dependency in inputs
    ):
        return 0, ""
    source.write_text(content, encoding="utf-8")
    result = subprocess.run(
        [sys.executable, "-B", str(ROOT / "check_lean.py"), "--compile", str(source)],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if result.returncode in (124, 134) and not unchanged:
        source.unlink()
    return result.returncode, result.stdout


def check_packet(clock, start, stop):
    name = f"B{clock:02}At{start:03}To{stop:03}"
    theorem = f"moderateTailColumn{clock}At{start}To{stop}"
    content = f"""import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem {theorem} : ∀ i : Fin {stop - start},
    roundedModerateTailCheck {clock} (2 * (i.val + {start}) + 1) = true := by decide

end CollatzResearch
"""
    code, output = write_and_check(name, content)
    if code == 0:
        return [(name, theorem, start, stop)]
    if code not in (124, 134) or stop - start == 1:
        print(output, end="", file=sys.stderr)
        raise SystemExit(code)
    middle = (start + stop) // 2
    print(f"Resource limit on clock {clock}, indices {start}–{stop - 1}. Dividing packet.", flush=True)
    return check_packet(clock, start, middle) + check_packet(clock, middle, stop)


def check_column(clock):
    packets = check_packet(clock, 0, SIZE // 2) + check_packet(clock, SIZE // 2, SIZE)
    imports = "\n".join(f"import {CERTIFICATES.name}.{name}" for name, _, _, _ in packets)
    lines = []
    indent = "  "
    for index, (_, theorem, start, stop) in enumerate(packets):
        if index < len(packets) - 1:
            lines.append(f"{indent}by_cases before_{stop} : i.val < {stop}")
            lines.append(f"{indent}· have checked := {theorem} ⟨i.val - {start}, by omega⟩")
        else:
            lines.append(f"{indent}have checked := {theorem} ⟨i.val - {start}, by omega⟩")
        inner = indent + ("  " if index < len(packets) - 1 else "")
        lines.append(f"{inner}change roundedModerateTailCheck {clock} (2 * (i.val - {start} + {start}) + 1) = true at checked")
        lines.append(f"{inner}rwa [show i.val - {start} + {start} = i.val by omega] at checked")
        if index < len(packets) - 1:
            lines.append(f"{indent}· skip")
            indent += "  "
    proof = "\n".join(lines)
    content = f"""{imports}

namespace CollatzResearch

theorem moderateTailColumn{clock} : CheckedModerateTailColumn {clock} := by
  intro i
{proof}

end CollatzResearch
"""
    dependencies = [CACHE / f"{name}.olean" for name, _, _, _ in packets]
    code, output = write_and_check(f"B{clock:02}", content, dependencies)
    if code != 0:
        print(output, end="", file=sys.stderr)
        raise SystemExit(code)
    print(f"Lean checked clock {clock} in {len(packets)} packets.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int, help="last clock, inclusive")
    args = parser.parse_args()
    if not 18 <= args.start <= args.stop <= 90:
        parser.error("use 18 <= start <= stop <= 90")
    for clock in range(args.start, args.stop + 1):
        check_column(clock)


if __name__ == "__main__":
    main()
