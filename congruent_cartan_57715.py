"""Enclose the first central derivatives of the inert Cartan companions."""

from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, getcontext
from pathlib import Path
import subprocess
import tempfile

from congruent_57715_counts import nonnegative_representations


NORM_CUTOFF = 16_000_000
VALUE_SCALE = 2**46
DELTA_SCALE = 2**36
RADIUS = D(1) / 4000
SOURCE = Path(__file__).with_suffix(".c").resolve()


def check_thermal_state():
    """Stop if macOS reports elevated thermal pressure."""
    state = subprocess.check_output(
        ["osascript", "-l", "JavaScript", "-e",
         'ObjC.import("Foundation"); $.NSProcessInfo.processInfo.thermalState'],
        text=True,
    ).strip()
    if state != "0":
        raise RuntimeError(f"macOS thermal state {state}")


def atan_reciprocal(denominator):
    x = D(1) / denominator
    total = D(0)
    term = x
    for k in range(40):
        total += term / (2 * k + 1)
        term *= -x * x
    return total


def euler_constant():
    n = D(64)
    bernoulli = [(1, 6), (-1, 30), (1, 42), (-1, 30), (5, 66),
                 (-691, 2730), (7, 6)]
    return (
        sum(D(1) / j for j in range(1, 65)) - n.ln() - 1 / (2 * n)
        + sum(D(a) / (b * 2 * k * n**(2 * k))
              for k, (a, b) in enumerate(bernoulli, 1))
    )


def phase_labels():
    def product(z, w):
        a, b = z
        c, d = w
        return (a * c - b * d) % 11, (a * d + b * c) % 11

    def representative(a, b):
        if a:
            return 1, b * pow(a, -1, 11) % 11
        return (0, 1) if b else None

    for generator in [(1, slope) for slope in range(11)] + [(0, 1)]:
        power = (1, 0)
        orbit = []
        for _ in range(12):
            orbit.append(representative(*power))
            power = product(power, generator)
        if len(set(orbit)) == 12 and orbit[3] == (1, 1):
            break
    else:
        raise AssertionError("No oriented Cartan generator")
    index = {coset: j for j, coset in enumerate(orbit)}
    labels = [[index.get(representative(a, b), -1) for b in range(11)]
              for a in range(11)]
    return generator, labels


def polynomials(x, gamma, pi):
    """Taylor coefficients in (n - anchor) / anchor for three kernels."""
    exp = (-x).exp()
    log = x.ln()
    series_one = D(0)
    series_two = D(0)
    term = D(1)
    for k in range(1, 145):
        term *= -x / k
        divided = term / k
        series_one += divided
        series_two += divided / k
    e1 = -gamma - log - series_one
    e2 = (log + gamma)**2 / 2 + pi**2 / 12 + series_two
    return [
        [exp, -x * exp, x*x * exp / 2, -x**3 * exp / 6],
        [e1, -exp, (x + 1) * exp / 2, -(x*x / 2 + x + 1) * exp / 3],
        [e2, -e1, (e1 + exp) / 2, -(e1 + exp + (x + 1) * exp / 2) / 3],
    ]


def write_tables(path, labels, pi):
    gamma = euler_constant()
    alpha = pi / (2 * D(2).sqrt() * (11 * 57715))
    assert D("0.000001749") < alpha < D("0.00000175")
    with path.open("w", encoding="ascii") as header:
        header.write(f"#define NORM_CUTOFF {NORM_CUTOFF}\n")
        header.write(f"#define DELTA_SCALE {DELTA_SCALE}LL\n")
        header.write("static const int labels[11][11] = {\n")
        for row in labels:
            header.write("{" + ",".join(map(str, row)) + "},\n")
        header.write("};\nstatic const int64_t kernels[][3][4] = {\n")

        def write_anchors(anchors):
            for n in anchors:
                rows = polynomials(n * alpha, gamma, pi)
                header.write("{")
                for row in rows:
                    header.write("{" + ",".join(str(int(v * VALUE_SCALE)) for v in row) + "},")
                header.write("},\n")

        write_anchors(range(1, 256))
        for level in range(8, NORM_CUTOFF.bit_length()):
            start = 1 << level
            write_anchors(range(start, min(2 * start, NORM_CUTOFF + 1), start // 256))
            if level % 4 == 3:
                check_thermal_state()
        header.write("};\n")


def run_native():
    check_thermal_state()
    getcontext().prec = 90
    pi = 16 * atan_reciprocal(5) - 4 * atan_reciprocal(239)
    generator, labels = phase_labels()
    with tempfile.TemporaryDirectory(prefix="bsd-cartan-") as temp:
        directory = Path(temp)
        write_tables(directory / "cartan_kernels.h", labels, pi)
        executable = directory / "cartan"
        subprocess.run(
            ["clang", "-O2", "-std=c11", "-Wall", "-Wextra", "-I", str(directory),
             str(SOURCE), "-o", str(executable)],
            check=True,
        )
        check_thermal_state()
        with subprocess.Popen([str(executable)], stdout=subprocess.PIPE, text=True) as worker:
            while True:
                try:
                    output, _ = worker.communicate(timeout=1)
                    break
                except subprocess.TimeoutExpired:
                    try:
                        check_thermal_state()
                    except BaseException:
                        worker.terminate()
                        raise
            if worker.returncode:
                raise RuntimeError(f"Cartan replay exited with code {worker.returncode}")
        check_thermal_state()
    buckets = {}
    for row in output.splitlines():
        k, j, a, b = map(int, row.split())
        buckets[k, j] = D(a) / VALUE_SCALE, D(b) / VALUE_SCALE
    assert len(buckets) == 36
    return generator, buckets


def intervals(buckets):
    half = D(1) / 2
    root = D(3).sqrt() / 2
    cosine = [D(1), root, half, D(0), -half, -root,
              D(-1), -root, -half, D(0), half, root]
    sine = [cosine[(3 - j) % 12] for j in range(12)]
    for t in range(1, 12):
        sign = -1 if t % 4 in (0, 1) else 1
        derivative = 2 if t == 6 else int(sign == -1)
        total = D(0)
        for j in range(12):
            a, b = buckets[derivative, j]
            total += a * cosine[t * j % 12] - b * sine[t * j % 12]
        midpoint = (4 if derivative == 2 else 2) * total
        yield t, sign, derivative, midpoint - RADIUS, midpoint + RADIUS


def main():
    counts = tuple(sum(m for _, _, _, m in nonnegative_representations(634865, 2, c))
                   for c in (32, 8))
    assert counts == (1408, 2816)
    generator, buckets = run_native()
    print(f"quadratic companion Tunnell counts {counts}")
    print(f"oriented generator {generator}")
    for t, sign, derivative, lower, upper in intervals(buckets):
        assert lower > 0
        lower = lower.quantize(D("0.00000001"), rounding=ROUND_FLOOR)
        upper = upper.quantize(D("0.00000001"), rounding=ROUND_CEILING)
        print(f"t={t:2d}, sign={sign:+d}, derivative={derivative}: "
              f"[{lower:.8f}, {upper:.8f}]")


if __name__ == "__main__":
    main()
