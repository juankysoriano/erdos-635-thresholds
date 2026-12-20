"""Independent finite checks for the first failure in Erdős Problem 635.

Run with Python 3.10+ and its standard library. The proof for all thresholds
is in FirstFailure.lean. These checks do not import the formal project.
"""

from functools import lru_cache
from itertools import combinations
from math import gcd


def require(condition, where):
    if not condition:
        raise ValueError(where)


def first_drop(t):
    return min([8*t] + [8*(k+1)*((t+2*k-1)//(2*k)) for k in range(1, 5)])


def independent_numbers(t, end):
    """For each prefix, compute the maximum by including or excluding a vertex."""
    adjacency = [0]*end
    for b in range(2, end+1):
        for a in range(1, b+1-t):
            if gcd(a, b) == b-a:
                adjacency[b-1] |= 1 << (a-1)
                adjacency[a-1] |= 1 << (b-1)

    @lru_cache(maxsize=None)
    def alpha(subset):
        left = subset
        top = 0
        chosen = 0
        while left:
            bit = left & -left
            left ^= bit
            neighbors = adjacency[bit.bit_length()-1] & subset
            if neighbors.bit_count() <= 1:
                # A maximum can include this leaf, swapping out its only
                # neighbor if necessary. Isolated vertices are always usable.
                return 1 + alpha((subset ^ bit) & ~neighbors)
            if neighbors.bit_count() > top:
                chosen, top = bit, neighbors.bit_count()
        if chosen == 0:
            return 0
        rest = subset ^ chosen
        return max(alpha(rest), 1 + alpha(rest & ~adjacency[chosen.bit_length()-1]))

    values = [alpha((1 << n)-1) for n in range(end+1)]
    alpha.cache_clear()
    return values


def labels(t, end):
    """Check all label fibers by their original pairwise divisibility test."""
    groups = {}
    for x in range(1, end+1):
        if x % 8 == 0 and x >= 4*t:
            continue
        if x % 2 or x < 2*t:
            z = x
        elif x < 4*t or x % 4:
            z = x//2
        else:
            z = 3*x//4
        require(0 < z <= x and (z < 2*t or z % 2), (t, x, z))
        groups.setdefault(z, []).append(x)
    for group in groups.values():
        for a, b in combinations(group, 2):
            require(b-a >= t and b % (b-a) == 0, (t, a, b))


def main():
    computed = []
    total = 0
    for t in range(1, 25):
        d = first_drop(t)
        values = independent_numbers(t, d+4)
        counts = [sum(x < 2*t or x % 2 == 1 or (x >= 4*t and x % 8 == 0)
                      for x in range(1, n+1)) for n in range(len(values))]
        drops = [n for n, (m, f) in enumerate(zip(values, counts)) if m != f]
        require(drops == list(range(d, d+5)), (t, drops))
        require(values[d] + 1 == counts[d], (t, d, values[d]))
        computed.append(d)
        total += len(values)
    print("First drops for t from 1 to 24", *computed)
    print(total, "prefix maxima checked against the original graph")
    for t in range(1, 401):
        labels(t, 17*t)
        high = range(8*((t+1)//2), 8*t+1, 8)
        bad = min((b for a, b in combinations(high, 2)
                   if b-a >= t and b % (b-a) == 0), default=8*t)
        require(bad == first_drop(t), (t, bad))
    print("Label fibers through 17t and first obstruction for t from 1 to 400")
    exceptions = [t for t in range(1, 10001) if first_drop(t) != 40*((t+7)//8)]
    require(exceptions[-1] == 66 and first_drop(66) == 352, exceptions)
    print("Last exception through 10000 is 66, with first drop at 352")


if __name__ == "__main__":
    main()
