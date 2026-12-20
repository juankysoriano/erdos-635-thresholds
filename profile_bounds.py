"""Rigorous enclosures for the #635 profile at rational slopes.

The finite graphs are solved by exact recursion. All integral weights
and tail bounds are fractions. This is a research calculator. Cost grows
quickly as the ratio decreases and the cutoff increases.
"""
import argparse
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import prod


def primes_to(k):
    primes = []
    for n in range(2, k + 1):
        if all(n % p for p in primes if p*p <= n):
            primes.append(n)
    return primes


def smooth_to(primes, end):
    values = [1]
    for p in primes:
        old = values[:]
        power = p
        while power <= end:
            values.extend(x*power for x in old if x*power <= end)
            power *= p
    return sorted(values)


def graph(vertices, threshold):
    """Bit adjacency, using the original difference condition."""
    n = len(vertices)
    masks = [0]*n
    active = free = odds = 0
    for i, x in enumerate(vertices):
        if x % 2:
            odds += 1
        elif x // (x & -x) < threshold:
            free |= 1 << i
        # The smaller endpoint of an edge is at least half the larger one.
        for j in range(bisect_right(vertices, (x-1)//2, 0, i),
                       bisect_right(vertices, x-threshold, 0, i)):
            if x % (x - vertices[j]) == 0:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
                active |= (1 << i) | (1 << j)
    return masks, active, free, odds


def local(vertices, threshold):
    masks, active, free, odds = graph(vertices, threshold)

    @lru_cache(maxsize=200000)
    def alpha(subset):
        if not subset:
            return 0
        left = subset
        top = -1
        while left:
            bit = left & -left
            left ^= bit
            nbrs = masks[bit.bit_length()-1] & subset
            degree = nbrs.bit_count()
            # Some optimum contains any specified leaf or isolated vertex.
            if degree < 2:
                return 1 + alpha(subset & ~(bit | nbrs))
            if degree > top:
                chosen, top = bit, degree
        # Split off one component, if possible, before branching.
        seen = frontier = chosen
        while frontier:
            bit = frontier & -frontier
            new = masks[bit.bit_length()-1] & subset & ~seen
            frontier = (frontier ^ bit) | new
            seen |= new
        if seen != subset:
            return alpha(seen) + alpha(subset ^ seen)
        drop = subset ^ chosen
        return max(alpha(drop), 1 + alpha(drop & ~masks[chosen.bit_length()-1]))

    m = len(vertices) - active.bit_count() + alpha(active)
    h = (free & ~active).bit_count() + alpha(free & active)
    alpha.cache_clear()
    return m, h, odds


def bounds(ratio, end):
    """Return pairs of exact bounds on m, h, D (in that order)."""
    if not isinstance(ratio, F) or not 0 < ratio <= 1 or end < 1:
        raise ValueError("use a rational ratio in (0,1] and a positive cutoff")
    p, q = ratio.numerator, ratio.denominator
    primes = primes_to(max(2, q//p))
    rho = prod(F(r-1, r) for r in primes)
    vertices = smooth_to(primes, end)
    # Work in units of 1/p. A vertex arrives at u, a threshold changes
    # just after d/ratio. Both u and d are smooth. Singletons have zero mass.
    events = sorted({p*u for u in vertices} |
                    {q*d for d in vertices if q*d <= p*end} | {p*end})
    m, h, delta = F(1, 2), F(0), F(0)
    for a, b in zip(events, events[1:]):
        prefix = vertices[:bisect_right(vertices, a//p)]
        A, B, O = local(prefix, a//q + 1)
        if A < B + O:
            raise ArithmeticError("the odd baseline failed")
        mass = rho * (F(p, a) - F(p, b))
        m += mass * (A-O)
        h += mass * B
        delta += mass * (A-O-B)
    # The integral of the count of all smooth even vertices is 1/2
    # after multiplication by rho. Subtract the part already integrated.
    tail = F(1, 2) - rho * sum((F(1, x)-F(1, end) for x in vertices
                              if x % 2 == 0), F(0))
    if tail < 0 or delta != m - F(1, 2) - h:
        raise ArithmeticError("integral identity failed")
    return (m, m+tail), (h, h+tail), (delta, delta+tail)


def density(ratio):
    """Closed formula on [1/6,1]."""
    if not isinstance(ratio, F) or not F(1, 6) <= ratio <= 1:
        raise ValueError("the closed profile requires a ratio in [1/6,1]")
    positive = lambda x: max(x, F(0))
    return (F(1, 2) + min(ratio, F(1, 2)) + positive(F(1, 8) - ratio/2)
            - positive(1-5*ratio)/40
            - F(3, 160)*positive(1-F(16, 3)*ratio)
            - F(3, 2560)*positive(1-F(256, 45)*ratio))


def outward(interval, places=9):
    scale = 10**places
    low, high = interval
    a = (low*scale)//1
    b = -((-high*scale)//1)
    def show(n):
        return f"{n//scale}.{n%scale:0{places}d}"
    return f"[{show(a)}, {show(b)}]"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ratio", type=F, help="e.g. 1/7")
    parser.add_argument("--cutoff", type=int, default=4096, help="upper limit of integration")
    parser.add_argument("--exact", action="store_true", help="also print the rational endpoints")
    args = parser.parse_args()
    for name, pair in zip(("m", "h", "D"), bounds(args.ratio, args.cutoff)):
        print(name, outward(pair))
        if args.exact:
            print(*pair)
    if args.ratio >= F(1, 6):
        print("Closed m", density(args.ratio))
