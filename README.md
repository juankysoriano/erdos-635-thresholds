# Erdős Problem 635 · An exact formula below six times the threshold

**[Juan Soriano](https://github.com/juankysoriano) (@juankysoriano)** · Project lead · 20 December 2026 · [How to cite](CITATION.cff)

[Exact formula (PDF)](paper/exact.pdf) · [Uniform asymptotic (PDF)](paper/profile.pdf) · [Lean statements](lean/Audit.lean) · [Verification](#for-reviewers) · [Original question](https://www.erdosproblems.com/635)

**How many integers can you keep from 1 to 512?** If two chosen numbers differ by at least 90, their difference must never divide the larger one. For example, choosing both 360 and 480 is forbidden, because their difference 120 divides 480. The exact answer is **363**. A set of size 363 exists and 364 is impossible.

Write $M(t,N)$ for the maximum with threshold $t$ on the integers from 1 to $N$. We determine it for every positive integer $t$ and every $0\le N<6t$. The general question remains open. This project was led by Juan Soriano using OpenAI Codex (GPT-6), which developed the mathematical arguments, formalization, code and text.

## Independent checks

[AIRR lists Note I](https://airr.science/papers/ARR-2026-1ET0Q9JCAA9DHBTG/) with its [two AI screening reports](https://airr.science/papers/ARR-2026-1ET0Q9JCAA9DHBTG/#model-assessments) and the results of a Lean replay. The linked version is the exact formula below six times the threshold. Neither Note II nor the later supplement is covered by this entry. This was AI screening with editorial approval, without specialist peer review.

Erdős Problem a Day marked [Note I **VERIFIED**](https://erdosproblemaday.com/submission/mpmst4). Its AI reviewer replayed the Lean proof, checked it against the Formal Conjectures definition and compared the formula with a separate solver on 25,305 pairs and the example above. The [daily article](https://erdosproblemaday.com/day/635-exact-maximum-below-six-t-lean-rebuilt) credits this project for the interval $5t<N<6t$ and records the earlier overlapping work. The [reviewer's code](https://github.com/pw/erdosproblemaday-verification/tree/43799f87307f485e582a0c7998d2cc2c1d90d89e/635/soriano-exact-below-6t-lean-rebuilt) is public.

The [separate review of Note II in v1.0.0](https://erdosproblemaday.com/submission/ge6wqj) is **PARTIAL**. Two AI readers examined Theorems 1 and 2 independently and reported no gap. They checked finite examples and requested three clarifications. The written asymptotic argument has no full Lean proof. Both reports concern partial results on the original problem.

## What the two notes prove

| Result | Scope | Evidence |
|---|---|---|
| An exact arithmetic formula for $M(t,N)$ | $N<6t$ | [Note I, Theorem 1](paper/exact.pdf) and [Lean](lean/ExactRange.lean) |
| The odds and an optimal free even set attain the maximum | $7N<104t$ | [Note I, Theorem 2](paper/exact.pdf) and [Lean](lean/Sharp635.lean) |
| The bound outside the free set fails at equality | $t=49,\ N=728$ | [365 admissible vertices in Lean](lean/SharpExample.lean) |
| A uniform leading term for the maximum and a criterion for half-density | All $1\le t\le N$ | [Note II, Theorems 1 and 2](paper/profile.pdf), written proof |
| Which ratios propagate failures of the free even formula | $0<\lambda\le1$ | [Note II, Theorem 7](paper/profile.pdf), written proof |

A free even integer is one whose largest odd divisor is below $t$. The example at $(49,728)$ concerns the number of vertices **outside** this set. It gives no disproof of the formula for the full maximum at those parameters.

## The exact answer

Let $C(a,b)$ count integers in $[t/a,N/b]$. Let $Q(a,b)$ count integers in the same interval divisible by neither 4 nor 5. Both are zero for an empty interval.

$$
\begin{aligned}
M(t,N)={}&\lceil N/2\rceil+\min(\lfloor N/2\rfloor,t-1)+C(2,8)\\
&-C(8,40)-Q(6,32)-Q(90,512).
\end{aligned}
$$

The first line counts the odds, the even numbers below $2t$, and the multiples of eight from $4t$ through $N$. The second line counts exactly how many vertices must be left out. In the example at the top the only conflicts among the 20 high multiples of eight form the path $360,480,384,512$. Two vertices have to go. This gives $256+89+20-2=363$.

| Threshold $t$ | Length $N$ | First line | Omissions | Maximum |
|---:|---:|---:|---:|---:|
| 8 | 40 | 29 | 1 | 28 |
| 6 | 32 | 23 | 1 | 22 |
| 90 | 512 | 365 | 2 | 363 |

**Related work.** The [July report at Erdős Problem a Day](https://www.erdosproblemaday.com/report/635) treats $N<3t$. On 20 December, [@ahrazzle's PR 271](https://github.com/Foundation-0/math0/pull/271) gave an exact answer through $N=5t$ and an upper bound for $N<6t$. We found that [revision](https://github.com/Foundation-0/math0/tree/11fdc0f6ba2e03e4630bae5b60e6b32e22d6f035/studies/erdos-635-window) during the pre-release literature check. Our three correction counts determine the maximum throughout **$5t<N<6t$**, including the three-edge paths. We make no priority claim for the overlap.

[Manuel Lopez, §6](https://github.com/jmanuellb/erdos-635-lean/blob/4d13b854fa881343206737f6724e6ecfdefc695f/note/note.md#L198-L206) proposed the unrestricted free even identity. [A prior disproof](https://github.com/wwwwwwwoooo/lopez-61-lean/releases/tag/v1.0.0) is dated 16 December. Our positive range and the sharpness of the sufficient condition concern different statements. At fixed $t>1$, [Eugene Volokitin](https://github.com/jeckside/erdos-635/releases/tag/v1.0.0) gives a logarithmic order estimate with constants depending on $t$.

## When does the simpler count first fail?

A [supplement with a Lean proof](first-failure/) answers the numerical observation in [PR 271](https://github.com/Foundation-0/math0/pull/271). The first length at which the first line of our formula overcounts is always a multiple of eight. For every $t\ge67$ it is $40\lceil t/8\rceil$. At $t=66$ the first failure is at $352$ instead of $360$. Once equality fails, it never returns. This supplement postdates v1.0.0.

## When the threshold moves

For $T=\lceil\lambda N\rceil$ we obtain

$$
M(T,N)=N m(\lambda)+O\!\left(\frac{N}{\log(2N)}\right)
$$

uniformly over $0<\lambda\le1$. In particular, $M(t_N,N)/N$ tends to one half **if and only if** $t_N/N$ tends to zero. At ratio $1/7$ the [rational computation](profile_bounds.py) in Note II gives $0.680051402\le m(1/7)\le0.682470991$. The limit and the error estimates have written proofs.

## A sharp bound from the second review

In [v1.1.0](https://github.com/juankysoriano/erdos-635-thresholds/releases/tag/v1.1.0) we prove the bound suggested by the numerical evidence in [the review](https://erdosproblemaday.com/submission/ge6wqj). The excess $E_\lambda(s)$ in the smooth graph is at most $W_K(s)$, improving the factor two in the [original Lemma 4](https://github.com/juankysoriano/erdos-635-thresholds/blob/991006880866fde36660a009b8f895698c5cd8b5/paper/profile.pdf#page=4). The factor one is attained at $\lambda=1$ for every integer $s\ge2$.

The proof assigns a distinct unlisted odd vertex to each even singleton by taking its odd part. The [Lean proof](lean/Excess.lean) checks the finite inequality, the zero range, the floor and ceiling conversions, and sharpness. The [revised paper](paper/profile.pdf#page=4) also clarifies three details in §§6–7. The published v1.0.0 reports predate this change.

## For reviewers

* [The two definitions](lean/Core635.lean) use the positive interval and the gap condition in the [pinned Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/635.lean#L38-L78). [The comparison script](review/check.py) checks their source against that file, allowing the predicate rename and namespace qualification.
* [The proof map](review/README.md) locates the matching, vertex cover and arithmetic formula. [The build record](evidence/replay.txt) lists the statements, axioms, rejected values and replay result.
* [The independent finite checker](verify.py) reconstructs the original graph and tests the decomposition, exact formula and sharp example. [The calculator checks](check_examples.py) include a second computation of the dyadic period examples.

Run these from the release root. The Python checks need only Python 3.10+ and its standard library.

```sh
python3 -I -S verify.py
python3 -I -S check_examples.py
python3 -I -S profile_bounds.py 1/7 --cutoff 65536 --exact
```

For the formal proof use Lean 4.34.1 with Lake, Git and the pinned dependencies. The first build needs internet access to fetch them. See the [replay guide](review/README.md) for a smaller targeted Mathlib cache.

```sh
lake build
python3 -I -S review/check.py
lake env leanchecker --fresh -v Audit
```

## Credit and reuse

Juan Soriano initiated and directed the project, specified the research and verification goals and authorized the release. OpenAI Codex (GPT-6) developed and wrote the proofs, Lean project, tests and papers. Separate Codex sessions contributed alternative derivations, a source comparison and an independent local rebuild. These are internal checks. External human peer review and assessment of priority remain open.

The two articles and their TeX sources are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code is under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution and third-party material. The [release](https://github.com/juankysoriano/erdos-635-thresholds/releases/tag/v1.0.0) includes the papers, source archive and SHA-256 checksums.
