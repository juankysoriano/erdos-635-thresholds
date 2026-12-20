"""Finite checks for the thresholds in Erdős Problem 635.

Only standard library modules are used. All arithmetic is exact.
These computations test finite identities. They cannot establish uniform
estimates with unspecified constants or priority.
"""
from functools import lru_cache
from math import gcd, comb
from itertools import product


def need(test, message):
    if not test:
        raise ValueError(message)


def odd(n):
    return n // (n & -n)


@lru_cache(maxsize=None)
def primes_of(n):
    result = []
    i = 2
    while i*i <= n:
        while n % i == 0:
            result.append(i)
            n //= i
        i += 1
    if n > 1:
        result.append(n)
    return tuple(result)


def smooth(n, k):
    return max(primes_of(n), default=1) <= k


def rough(n, k):
    return min(primes_of(n), default=k+1) > k


def mask(s):
    return sum(1 << (x-1) for x in s)


def graph_numbers(n, t, k=None):
    """Use gcd edges for the full graph, multiplier edges for smooth graphs."""
    vertices = {v for v in range(1, n+1) if k is None or smooth(v, k)}
    free = {v for v in vertices if v % 2 == 0 and odd(v) < t}
    adjacency = [0]*n
    if k is None:
        edges = ((x, y) for y in range(1, n+1) for x in range(1, y+1-t)
                 if gcd(x, y) == y-x)
    else:
        edges = ((y-d, y) for d in range(t, n//2+1)
                 for y in range(2*d, n+1, d) if y in vertices and y-d in vertices)
    for x, y in edges:
        adjacency[x-1] |= 1 << (y-1)
        adjacency[y-1] |= 1 << (x-1)

    @lru_cache(maxsize=None)
    def alpha(subset):
        left = subset
        top = -1
        chosen = 0
        while left:
            bit = left & -left
            left -= bit
            nbrs = adjacency[bit.bit_length()-1] & subset
            if not nbrs:
                return 1 + alpha(subset ^ bit)
            if nbrs.bit_count() == 1:
                return 1 + alpha((subset ^ bit) & ~nbrs)
            if nbrs.bit_count() > top:
                chosen, top = bit, nbrs.bit_count()
        if chosen == 0:
            return 0
        drop = subset ^ chosen
        return max(alpha(drop), 1 + alpha(drop & ~adjacency[chosen.bit_length()-1]))

    values = alpha(mask(vertices)), alpha(mask(free)), sum(x % 2 for x in vertices)
    alpha.cache_clear()
    return values


local_graph = lru_cache(maxsize=None)(graph_numbers)


def count_interval(a, b, d=1):
    return max(0, b//d - (a-1)//d)


def count_special(a, b):
    # Exclude multiples of 4 and of 5.
    return sum(sign*count_interval(a, b, d) for sign, d in
               ((1,1),(-1,4),(-1,5),(1,20)))


def high_block(t, n):
    high = count_interval(4*t, n, 8)
    a = count_interval((t+7)//8, n//40)
    b = count_special((t+5)//6, n//32)
    bab = count_special((t+89)//90, n//512)
    return high - a - b - bab


def formula(t, n):
    need(1 <= t and 0 <= n < 6*t, "range")
    return (n+1)//2 + min(n//2, t-1) + high_block(t, n)


def full_tests():
    whole = comparisons = 0
    for n in range(1, 73):
        for t in range(1, n+1):
            direct = graph_numbers(n,t)
            m,h,o = direct
            need(m >= h + o and o == (n+1)//2, ("baseline",n,t))
            if 7*n < 104*t:
                need(m == h + o, ("range",n,t))
            if n < 6*t:
                need(m == formula(t,n), ("closed formula",n,t,m,formula(t,n)))
            whole += 1
            for numerator in (2*t, 2*t-1):
                # lambda is numerator/(2*n), so ceil(lambda*n)=t.
                for k in {max(2, 2*n//numerator), max(2, 2*n//numerator+3)}:
                    terms = [local_graph(n//q,(t+q-1)//q,k)
                             for q in range(1,n+1) if rough(q,k)]
                    total = tuple(map(sum,zip(*terms)))
                    need(direct == total, ("fiber error",t,n,k,numerator,total,direct))
                    comparisons += 1
    print(whole, "global maxima with", comparisons, "factorization checks")


def independent_high_test(t, n):
    # Greedy leaf removal on the actual high graph, retaining only true free
    # vertices. Uses no matching formula and makes no assumption on valuations.
    vertices = {a for a in range(4*t, n+1, 2) if odd(a)<t}
    graph = {a:set() for a in vertices}
    for y in vertices:
        for x in range(4*t,y-t+1,2):
            if x in vertices and gcd(x,y) == y-x:
                graph[x].add(y)
                graph[y].add(x)
    leaves = {a for a in vertices if len(graph[a])<=1}
    chosen = 0
    while leaves:
        v = leaves.pop()
        if v not in graph:
            continue
        chosen += 1
        for u in (set(graph[v]) | {v}):
            for z in graph[u]:
                graph[z].remove(u)
                if len(graph[z])<=1:
                    leaves.add(z)
            del graph[u]
    need(not graph, ("cycle", t,n))
    need(chosen == high_block(t,n), ("matching",t,n,chosen,high_block(t,n)))


def high_tests():
    checks = 0
    for t in range(1, 781):
        for n in {4*t, 6*t-1, 5*t-1, 5*t, 16*t//3, 256*t//45,
                  min(6*t-1, 256*t//45+1), (577*t)//100}:
            independent_high_test(t,n)
            checks += 1
    need(high_block(90,512) == count_interval(360,512,8)-1-1,
         "first BAB fixture")
    print(checks, "independent high-block optima including BAB paths")


def list_tests():
    limit = 256
    div = {x:[d for d in range(2,x+1) if x%d==0]
           for x in range(1,limit+1)}
    l = {x:max((d*min(primes_of(d)) for d in ds),default=1)
         for x,ds in div.items()}
    for x in range(1,limit+1):
        for i in range(1, len(primes_of(x))+1):
            b = 1
            for p in primes_of(x)[:i]:
                b *= p
            need(l[x] >= (x//b)*l[b], ("prefix inequality",x,b))
    cases = optima = sharp = 0
    for k in (2,3,4,5,7,8,11,13,16,30):
        for s in range(1,limit+1):
            sm = {x for x in range(1,s+1) if smooth(x,k)}
            good = {x for x in sm if l[x]<=s}
            prim = {d for d in sm-good if all(l[v]<=s for v in div[d] if v<d)}
            covered = [x for d in prim for x in range(d,s+1,d)]
            need(set(covered)==sm-good and len(set(covered))==len(covered), ("partition",s,k))
            for d in prim:
                need(d*k>s and d*min(primes_of(d))>s, ("length",s,k,d))
                if d%2==0:
                    need(d//2 in good and 2*d>s, ("even singleton",s,k,d))
            # The odd parts, unlike d//2, all lie on the odd side of
            # the unlisted set. Distinct even starts must use distinct parts.
            labels = [odd(d) for d in prim if d%2==0]
            need(len(set(labels)) == len(labels) and set(labels) <= good,
                 ("odd part collision or omission",s,k))
            if s >= 2:
                need(set(labels) == {x for x in good if x%2}, ("coverage",s,k))
            if s <= 96 or k <= 5:
                # The largest t permitted by the finite proof maximizes
                # the left hand side for each fixed pair of parameters.
                t = s if k == 2 else s//k+1
                a,_,o = local_graph(s,t,k)
                need(0 <= a-o <= len(good), ("Lemma 4",s,k,t,a,o,len(good)))
                optima += 1
                if k == 2 and s >= 2:
                    need(0 < a-o == len(good), ("sharpness",s))
                    sharp += 1
            cases += 1
    print(cases, "primitive partitions, prime-prefix inequalities and odd-part injections")
    print(optima, "checks of the sharp Lemma 4 including", sharp, "positive equality cases at K=2")


def sieve_tests():
    cases = 0
    for u in (32,47,48,64):
        b = [u//16+j for j in range(4)]
        for hits in product(range(13),repeat=4):
            upper = []
            gap = []
            for h,j in zip(hits,b):
                upper.append(sum((-1)**i * comb(h,i) for i in range(2*j+1)))
                gap.append(comb(h,2*j))
            total = upper[0]*upper[1]*upper[2]*upper[3]
            lower = total
            for i,g in enumerate(gap):
                piece = g
                for j,v in enumerate(upper):
                    if i!=j:
                        piece *= v
                lower -= piece
            need(lower <= int(not any(hits)) <= total, ("Bonferroni", u,hits))
            cases += 1
    print(cases, "four-band pointwise Bonferroni inequalities")



def label_exchange():
    # The five even vertices and all their odd neighbours at equality.
    n, t = 728, 49
    five = {392, 504, 648, 686, 728}
    holes = {343, 441, 567, 637}
    neighbors = {x for x in range(1,n+1,2) for y in five
                 if abs(x-y) >= t and gcd(x,y) == abs(x-y)}
    need(neighbors == holes and 7*n == 104*t, "neighborhood")
    kept = (set(range(1,n+1,2)) - holes) | five
    need(len(kept) == 365 and all(odd(x)>=t for x in five), "cardinality")
    need(not any(y-x>=t and gcd(x,y)==y-x for x in kept for y in kept), "validity")
    # Negative controls for strict inequality, missing holes and missing corrections.
    need(any(kept.isdisjoint({x}) and abs(x-y) >= t and gcd(x,y) == abs(x-y)
             for x in holes for y in five), "added odd vertex was not rejected")
    need(formula(90,512) == 363 and count_special(1,1) == 1, "BAB control")
    try:
        formula(49, 6*49)
    except ValueError:
        pass
    else:
        raise ValueError("the strict endpoint was accepted")
    print("Sharp boundary, 365 vertices, negative controls passed")


def subpath_tests():
    # A separate expression counts oriented alternating subpaths of each length.
    # This uses neither the matching nor the cover in the Lean proof.
    def alternate(t,n):
        low, high = (t+1)//2, n//8
        def c(a,b):
            return max(0, high//b - (low-1)//a)
        nu = (c(3,4) + c(4,5) - c(15,20) - c(12,16) + c(45,64) + c(60,80)
              - c(225,320) - c(180,256) + c(900,1280))
        return max(0, high-low+1) - nu

    count = 0
    for t in range(1,401):
        for n in range(4*t,6*t):
            need(high_block(t,n)==alternate(t,n), ("subpaths", t,n))
            count += 1
    print(count, "alternating subpath comparisons")


if __name__=="__main__":
    full_tests()
    high_tests()
    list_tests()
    sieve_tests()
    label_exchange()
    subpath_tests()
