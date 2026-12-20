"""Regression tests for the two notes. Only the standard library is needed."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


root = Path(__file__).resolve().parent
profile = run_path(str(root / "profile_bounds.py"))
free = run_path(str(root / "period.py"))
verify = run_path(str(root / "verify.py"))
need = verify["need"]


def graph_checks():
    local = profile["local"]
    for n in range(1, 41):
        for t in range(1, n+1):
            trial = local(list(range(1, n+1)), t)
            direct = verify["graph_numbers"](n,t)
            need(trial == direct, ("graph", n, t, trial, direct))
    print("820 direct comparisons of the two graph implementations")


def enclosures():
    bounds = profile["bounds"]
    density = profile["density"]
    slopes = [F(1,6), F(45,256), F(3,16), F(1,5), F(1,4), F(1,2), F(1)]
    for s in slopes:
        m = density(s)
        for end in (1, 64, 4096):
            expected = (m, m-F(1,2), F(0))
            for (lo,hi), value in zip(bounds(s,end), expected):
                need(lo <= value <= hi, ("enclosure", s, end, value, lo, hi))
    example = bounds(F(1,7), 65536)[0]
    # Endpoints also calculated separately by a midpoint method with
    # independent-set recursion on high free vertices in 613 intervals.
    need(example == (F(67190827289024147,98802571392000000),
                    F(15803880188511187,23156852670000000)), "ratio 1/7")
    need(profile["outward"](example) == "[0.680051402, 0.682470991]", "rounding")
    print("21 profile enclosures and the rational endpoints at 1/7")


def period_checks():
    def h(t,n):
        # Build the whole free graph with no division into dyadic bands.
        verts = []
        for u in range(1,t,2):
            x = 2*u
            while x <= n:
                verts.append(x)
                x *= 2
        return profile["local"](sorted(verts),t)[0]
    need(free["period"](4) == (4,3,2), "Note II, Proposition 8")
    nchecks = 0
    for t in range(1,13):
        j,p,c = free["period"](t)
        for n in range(2**j, 2**j+33):
            need(h(t,n*(2**p)) == c + h(t,n), ("dyadic shift", t,n,p,c))
            nchecks += 1
    print(nchecks, "eventual shifts checked on unsplit free graphs")


if __name__ == "__main__":
    graph_checks()
    enclosures()
    period_checks()
