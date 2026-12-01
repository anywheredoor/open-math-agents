"""Exact Tunnell counts for the three quadratic companions of E_57715."""

from math import isqrt


def primes_through(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            count = (limit - p * p) // p + 1
            sieve[p * p :: p] = b"\x00" * count
    return [p for p in range(2, limit + 1) if sieve[p]]


def binary_norm_count(m: int, primes: list[int]) -> int:
    """Count signed solutions to y² + 2x² = m for positive odd m."""
    count = 2
    for p in primes:
        if p * p > m:
            break
        exponent = 0
        while m % p == 0:
            m //= p
            exponent += 1
        if p % 8 in (1, 3):
            count *= exponent + 1
        elif p % 8 in (5, 7) and exponent % 2 == 1:
            return 0
    if m == 1:
        return count
    return 2 * count if m % 8 in (1, 3) else 0


def tunnel_counts(d: int, primes: list[int]) -> tuple[int, int]:
    """Return the counts with z coefficients 32 and 8 for odd d."""
    even_z = 0
    all_z = 0
    for z in range(isqrt(d // 8) + 1):
        count = binary_norm_count(d - 8 * z * z, primes)
        if z:
            count *= 2
        all_z += count
        if z % 2 == 0:
            even_z += count
    return even_z, all_z


if __name__ == "__main__":
    parameters = (57715, 57715 * 41, 57715 * 73, 57715 * 41 * 73)
    expected = (0, 64, -64, -256)
    primes = primes_through(isqrt(max(parameters)))
    assert all(d % 8 == 3 and all(d % (p * p) for p in primes) for d in parameters)
    for d, coefficient in zip(parameters, expected, strict=True):
        a, b = tunnel_counts(d, primes)
        assert 2 * a - b == coefficient
        print(f"d={d} A={a} B={b} 2A-B={coefficient}")
