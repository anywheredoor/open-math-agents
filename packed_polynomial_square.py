from ctypes import CDLL, c_int, c_size_t, c_ubyte, c_void_p
from functools import cache
from math import gcd, prod
from os import environ


@cache
def packed_backend():
    library = environ.get("NS_PACKED_SQUARE_LIB")
    if not library:
        return None
    try:
        square = CDLL(library).square_difference
    except (OSError, AttributeError):
        return None
    square.argtypes = [c_void_p, c_void_p, c_size_t, c_void_p, c_size_t]
    square.restype = c_int
    return square


def mixed_radix_grid(terms, use_decay_coordinates):
    points = [(b - k - j if use_decay_coordinates else b, k, j, value) for b, k, j, value in terms]
    axes = tuple(zip(*(point[:3] for point in points)))
    minima = tuple(min(axis) for axis in axes)
    steps = tuple(gcd(*(value - lo for value in axis)) or 1 for axis, lo in zip(axes, minima))
    widths = tuple(2 * ((max(axis) - lo) // step) + 1 for axis, lo, step in zip(axes, minima, steps))
    return points, minima, steps, widths, use_decay_coordinates


def packed_square(terms):
    square = packed_backend()
    if square is None or len(terms) < 512:
        return None
    terms = [term for term in terms if term[3]]
    if not terms:
        return {}
    if len({tuple(term[:3]) for term in terms}) != len(terms):
        return None
    points, minima, steps, widths, use_decay_coordinates = min(
        (mixed_radix_grid(terms, choice) for choice in (False, True)), key=lambda grid: prod(grid[3]))
    columns, layers = widths[1:]
    slots = prod(widths)
    # A coefficient of the square has at most one complementary term per input term.
    coefficient_bits = max(abs(value).bit_length() for _, _, _, value in points)
    digit_width = (2 * coefficient_bits + (len(points) - 1).bit_length() + 8) // 8
    if slots * digit_width > 50_000_000 or 4 * slots > len(terms)**2:
        return None

    size = (slots + 1) // 2 * digit_width
    positive, negative = bytearray(size), bytearray(size)
    for b, k, j, value in points:
        first, second, third = ((x - lo) // step for x, lo, step in zip((b, k, j), minima, steps))
        offset = ((first * columns + second) * layers + third) * digit_width
        destination = positive if value > 0 else negative
        destination[offset:offset + digit_width] = abs(value).to_bytes(digit_width, "little")
    raw = bytearray(slots * digit_width)
    if not square((c_ubyte * size).from_buffer(positive), (c_ubyte * size).from_buffer(negative), size,
                  (c_ubyte * len(raw)).from_buffer(raw), len(raw)):
        return None

    result = {}
    carry, base = 0, 1 << (8 * digit_width)
    for index, start in enumerate(range(0, len(raw), digit_width)):
        value = int.from_bytes(raw[start:start + digit_width], "little") + carry
        carry = int(value >= base // 2)
        value -= carry * base
        if value:
            row, third = divmod(index, layers)
            first, second = divmod(row, columns)
            b, k, j = (2 * lo + step * exponent for lo, step, exponent in zip(minima, steps, (first, second, third)))
            if use_decay_coordinates:
                b += k + j
            result[b, k, j] = value
    assert carry == 0
    return result


def packed_product(left, right):
    if len(left) * len(right) < 2**15 or packed_backend() is None:
        return None
    axes_left = tuple(zip(*(term[:3] for term in left)))
    axes_right = tuple(zip(*(term[:3] for term in right)))
    origins_left = tuple(min(axis) for axis in axes_left)
    origins_right = tuple(min(axis) for axis in axes_right)
    steps = tuple(gcd(*(a - l for a in axes_left[d]), *(b - r for b in axes_right[d])) or 1
                  for d, (l, r) in enumerate(zip(origins_left, origins_right)))
    tag_axis = min(range(3), key=lambda d: max(max(axes_left[d]) - origins_left[d],
                                               max(axes_right[d]) - origins_right[d]) // steps[d])

    # Use even powers for the left operand and odd powers for the right.
    # The odd part of the square is exactly twice their product.
    tagged = []
    for parity, terms, origins in ((0, left, origins_left), (1, right, origins_right)):
        for *powers, value in terms:
            coordinates = [(power - origin) // step for power, origin, step in zip(powers, origins, steps)]
            coordinates[tag_axis] = 2 * coordinates[tag_axis] + parity
            tagged.append((*coordinates, value))
    square = packed_square(tagged)
    if square is None:
        return None

    origins = [a + b for a, b in zip(origins_left, origins_right)]
    product = {}
    for key, value in square.items():
        if key[tag_axis] % 2:
            assert value % 2 == 0
            coordinates = list(key)
            coordinates[tag_axis] //= 2
            powers = tuple(origin + step * coordinate for origin, step, coordinate in zip(origins, steps, coordinates))
            product[powers] = value // 2
    return product
