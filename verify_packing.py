"""Reproduce the checks in the research note. Run with Python 3.10 or later."""

from functools import cache
from itertools import pairwise, permutations
from math import factorial


def make_pattern(delay, spare_gap, padding=0):
    """Return a one-line permutation, using its rank order and positional order."""
    if delay < 2 or spare_gap not in (1, 2) or padding < 0:
        raise ValueError("Expected delay >= 2, spare_gap in {1, 2}, and padding >= 0")

    fillers = [f"p{i}" for i in range(padding)]
    rank_order = []
    prefix = []
    suffix = []
    for i in range(1, delay + 1):
        left, right = f"x{i}", f"y{i}"
        rank_order.append(left)
        if i == 1:
            rank_order.extend(fillers)
        if i == spare_gap:
            rank_order.append("e")
        if i >= 2:
            rank_order.extend((f"u{i-1}", f"v{i-1}"))
        rank_order.append(right)
        prefix.extend((left, right))
        suffix.extend((f"u{i}", f"v{i}"))
    rank_order.extend((f"u{delay}", f"v{delay}", "z"))

    ranks = {symbol: rank for rank, symbol in enumerate(rank_order, start=1)}
    positions = prefix + fillers + ["e", "z"] + suffix
    return tuple(ranks[symbol] for symbol in positions)


def count_packings(pattern, overlap, windows):
    """Count all orders consistent with the comparisons in the prescribed windows."""
    size = len(pattern)
    if sorted(pattern) != list(range(1, size + 1)):
        raise ValueError("The pattern must be a permutation of 1 through its length")
    if not 0 < overlap < size or windows < 1:
        raise ValueError("Expected a proper positive overlap and at least one window")

    stride = size - overlap
    total = size + (windows - 1) * stride
    full = (1 << total) - 1
    predecessors = [0] * total
    successors = [set() for _ in range(total)]
    ordered_positions = sorted(range(size), key=pattern.__getitem__)
    for window in range(windows):
        start = window * stride
        for lower, upper in pairwise(ordered_positions):
            lower += start
            upper += start
            predecessors[upper] |= 1 << lower
            successors[lower].add(upper)

    @cache
    def count(used, available):
        if not available:
            return int(used == full)
        ways = 0
        choices = available
        while choices:
            bit = choices & -choices
            choices ^= bit
            position = bit.bit_length() - 1
            extended = used | bit
            next_available = available ^ bit
            for child in successors[position]:
                if predecessors[child] & ~extended == 0:
                    next_available |= 1 << child
            ways += count(extended, next_available)
        return ways

    first = sum(1 << i for i, required in enumerate(predecessors) if not required)
    answer = count(0, first)
    count.cache_clear()
    return answer


def brute_count(pattern, overlap, windows):
    """Test the definition literally by enumerating entire permutations."""
    size = len(pattern)
    stride = size - overlap
    length = size + (windows - 1) * stride
    starts = range(0, length - size + 1, stride)
    order = sorted(range(size), key=pattern.__getitem__)
    return sum(
        all(sorted(range(size), key=row[start:start + size].__getitem__) == order
            for start in starts)
        for row in permutations(range(length))
    )


def run_checks():
    for pattern in permutations((1, 2, 3)):
        for overlap in (1, 2):
            for windows in (2, 3):
                actual = count_packings(pattern, overlap, windows)
                if actual != brute_count(pattern, overlap, windows):
                    raise AssertionError((pattern, overlap, windows, actual))
    print("Direct counting agrees with full permutation enumeration in 24 controls.")

    checked = 0
    for delay in range(2, 9):
        for padding in range(4):
            patterns = [make_pattern(delay, gap, padding) for gap in (1, 2)]
            table = []
            for windows in range(1, delay + 3):
                a, b = (count_packings(p, 2 * delay, windows) for p in patterns)
                if windows <= delay:
                    valid = a == b == factorial(windows) ** 2
                elif windows == delay + 1:
                    valid = (a == factorial(windows) ** 2
                             and b - a == factorial(delay) ** 2)
                else:
                    valid = b > a
                if not valid:
                    raise AssertionError((delay, padding, windows, a, b))
                table.append((windows, a, b))
                checked += 2
            if delay == 5 and padding == 0:
                print("Length 22, overlap 10")
                for label, pattern in zip(("A", "B"), patterns):
                    print(f"{label} = {pattern}")
                print("windows          A          B")
                for windows, a, b in table:
                    print(f"{windows:7} {a:10,} {b:10,}")
    print(f"PASS: {checked} exact counts across all 28 lengths from 10 to 37.")


if __name__ == "__main__":
    run_checks()
