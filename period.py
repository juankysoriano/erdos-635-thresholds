"""Exact eventual shift for H(t,N), the free even subproblem of #635.

Enumerate independent subsets within each full dyadic band. The recurrence
is exponential in t. No assertion about a corresponding period for M is made.
"""
import argparse
from fractions import Fraction


def layer(t, j):
    """Free positive evens in [2^j, 2^(j+1))."""
    vertices = []
    for u in range(1, t, 2):
        a = j - (u.bit_length() - 1)
        if a >= 1:
            vertices.append(u << a)
    return sorted(vertices)


def avoids(x, y, t):
    gap = abs(x - y)
    return gap < t or x % gap != 0


def states(vertices, t):
    result = [()]
    for v in vertices:
        result.extend([s + (v,) for s in result if all(avoids(v,x,t) for x in s)])
    return result


def transitions(left, right, t):
    return [tuple(i for i, a in enumerate(left)
                  if all(avoids(x,y,t) for x in a for y in b)) for b in right]


def step(values, succ, permitted):
    return tuple(len(s) + max(values[i] for i in prev)
                 for s, prev in zip(succ, permitted))


def period(t):
    if t < 1:
        raise ValueError("use a positive integer threshold")
    if t == 1:
        return 0, 1, 0
    start = (t-1).bit_length() + (t-1).bit_length() - 1
    old, values = [()], (0,)
    for j in range(start+1):
        new = states(layer(t,j),t)
        values = step(values, new, transitions(old, new, t))
        old = new
    # From here each band is twice the preceding band. Every difference
    # in or between the two bands is a multiple of 2^ceil(log_2 t).
    doubled = [tuple(2*x for x in s) for s in old]
    permitted = transitions(old, doubled, t)
    history = {}
    while True:
        maximum = max(values)
        key = tuple(v-maximum for v in values)
        if key in history:
            k, initial = history[key]
            return k+1, j-k, maximum-initial
        history[key] = (j, maximum)
        values = step(values, doubled, permitted)
        j += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("threshold", type=int)
    args = parser.parse_args()
    t = args.threshold
    start, p, c = period(t)
    print(f"H({t}, 2^{p} N) = H({t}, N) + {c} for N >= 2^{start}")
    print(f"Coefficient of log_2 N in H = {Fraction(c,p)}")
