"""Exact genus and 2-descent checks for the rank-five fields of E_57715."""

from itertools import combinations
from math import gcd, isqrt, prod


BASE_PRIMES = (5, 7, 17, 97)
SEED_PRIMES = (3, 5, 7, 13, 17, 41, 97)
SEED_DISCRIMINANT = -3 * 13 * 41


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def splits(discriminant, prime):
    """Kronecker symbol equal to one at a prime coprime to the discriminant."""
    if prime == 2:
        return discriminant % 8 in (1, 7)
    return pow(discriminant % prime, (prime - 1) // 2, prime) == 1


def genus_class_number_is_odd(primes):
    """Test oddness for Q(sqrt(-prod(primes))) by Rédei's second criterion."""
    number = prod(primes)
    factors = [(p if p % 4 == 1 else -p, p) for p in primes]
    if number % 4 == 1:
        factors.append((-4, 2))
    assert prod(discriminant for discriminant, _ in factors) == (-number if number % 4 == 3 else -4 * number)
    for left in subsets(factors[:-1]):
        if not left:
            continue
        right = [factor for factor in factors if factor not in left]
        left_discriminant = prod(discriminant for discriminant, _ in left)
        right_discriminant = prod(discriminant for discriminant, _ in right)
        if (all(splits(right_discriminant, prime) for _, prime in left)
                and all(splits(left_discriminant, prime) for _, prime in right)):
            return False
    return True


def monsky_rank(primes):
    """Eliminate the binary rows of the odd-parameter Monsky matrix."""
    size = len(primes)
    top, bottom = [], []
    for i, prime in enumerate(primes):
        row = sum(int(not splits(other, prime)) << j for j, other in enumerate(primes) if j != i)
        row |= (row.bit_count() % 2) << i
        two = int(not splits(2, prime)) << i
        minus_two = int(not splits(-2, prime)) << i
        top.append((row ^ two) | (two << size))
        bottom.append(two | ((row ^ minus_two) << size))
    pivots = {}
    for row in top + bottom:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return len(pivots)


def main():
    assert all(all(p % a for a in range(2, isqrt(p) + 1)) for p in SEED_PRIMES)
    parameter = prod(SEED_PRIMES)
    assert parameter == 92286285 and parameter == prod(BASE_PRIMES) * -SEED_DISCRIMINANT
    assert parameter % 8 == 5 and SEED_DISCRIMINANT % 8 == 1
    assert all(splits(SEED_DISCRIMINANT, p) for p in BASE_PRIMES)

    blocks = [ps for ps in subsets(SEED_PRIMES) if ps and prod(ps) % 8 == 1 and genus_class_number_is_odd(ps)]
    assert sorted(map(prod, blocks)) == [105, 273, 10185, 26481, 73185, 190281]
    assert all(gcd(prod(a), prod(b)) > 1 for a, b in combinations(blocks, 2))
    active = [prod(ps) for ps in blocks if genus_class_number_is_odd(tuple(p for p in SEED_PRIMES if p not in ps))]
    assert sorted(active) == [10185, 26481, 73185, 190281]
    assert genus_class_number_is_odd(SEED_PRIMES)
    assert (1 + len(active)) % 2 == 1

    rank = monsky_rank(SEED_PRIMES)
    assert rank == 13
    assert [splits(41, p) for p in (3, 5, 7, 13, 17, 97)] == [False, True, False, False, False, False]
    print(f"D={SEED_DISCRIMINANT}, twist parameter {parameter}: five nonzero genus terms modulo 2.")
    print(f"Monsky matrix rank {rank}, pure 2-Selmer dimension {2 * len(SEED_PRIMES) - rank}.")
    print("Replacing 41 by a prime with the same residue modulo 8 and the same six Legendre symbols preserves the certificate.")

    for ramified in ((1279,), (3, 197), (11, 61), (13, 67), (3, 13, 41)):
        discriminant = -prod(ramified)
        assert discriminant % 8 == 1 and all(splits(discriminant, p) for p in BASE_PRIMES)
        primes = BASE_PRIMES + ramified
        dimension = 2 * len(primes) - monsky_rank(primes)
        assert dimension == 7 - 2 * len(ramified)
        print(f"D={discriminant}: pure 2-Selmer dimension {dimension}, attaining the descent bound.")


if __name__ == "__main__":
    main()
