# The exact first failure of the window bound in Erdős 635

**[Juan Soriano](https://github.com/juankysoriano) (@juankysoriano)** · Project lead · 20 December 2026

Mathematical arguments, code and writing by OpenAI Codex (GPT-6). A separate Codex session contributed the sharp cutoff at 67 and reviewed the argument. No external review is claimed.

**Question.** The [numerical observation in Foundation-0/math0 PR 271](https://github.com/Foundation-0/math0/tree/11fdc0f6ba2e03e4630bae5b60e6b32e22d6f035/studies/erdos-635-window) lists the first failure of a proposed expression $F$ for thresholds $1$ through $24$. Each is a multiple of eight. We give the formula for every threshold and show that equality never returns. For instance, the first failure at threshold 66 is at 352. From threshold 67 onward the answer has a single term. The unrestricted maximum remains open.

Write $M(t,N)$ for the independence number on $[1,N]$, with $x<y$ joined when $y-x\ge t$ divides $y$. Let $B$ be the odd vertices together with the even vertices below $2t$, and let $V$ be the multiples of eight from $4t$ through $N$. Put $F=|B|+|V|$, exactly as in the PR.

**Theorem.** For $t\ge1$ put
$$
 D(t)=\min\left(\{8t\}\cup
 \left\{8(k+1)\left\lceil\frac{t}{2k}\right\rceil:1\le k\le4\right\}\right).
$$
Then $M=F$ precisely when $N<D(t)$. At $N=D(t)$ the maximum is $F-1$. In fact, for every $N$ we have $M\le |B|+\alpha(V)$, with equality for $N<8t$.

**Corollary.** For every $t\ge67$,
$
 D(t)=40\left\lceil\frac{t}{8}\right\rceil.
$
This fails for the last time at $t=66$, where the first drop is at $352$ instead of $360$. Check the formula for $67\le t\le90$ by substitution. Increasing $t$ by 24 raises the last term by 120 and the four alternatives by 192, 192, 144 and 128 respectively. This proves the assertion by induction.

**Upper bound.** Assign each selected $x\notin V$ to a member of $B$. Fix the vertices of $B$ and send the other even vertices to $x/2$ if $x<4t$ or $x\equiv2\bmod 4$, and to $3x/4$ otherwise. Every moving vertex conflicts with its image. If two different moving vertices share an image they must be $4v,6v$ with $v\ge t$ odd. Their difference $2v$ divides $6v$, so both cannot be selected. This proves injectivity for every $N$. The set $V$ contributes at most $\alpha(V)$.

**Lower bound up to the first obstruction.** For $N<8t$ every even element of $B\cup V$ has odd part below $t$, so it has no odd neighbor. A smaller endpoint $x$ of an edge satisfies $2t\le y\le2x$. Hence a low even vertex of $B$ can be adjacent neither to another low vertex nor to a member of $V$. We can use all of $B$ and an optimal selection from $V$.

**First edge.** Two adjacent members of $V$ have the form $kd,(k+1)d$ with $8\mid d$, $d\ge t$ and $kd\ge4t$. For $1\le k\le4$ the smallest possible $d$ is $8\lceil t/(2k)\rceil$. For $k>4$ the edge with multiplier $4$ and the same $d$ ends earlier. Thus the minimum over the four displayed terms is the first length admitting any such edge. This obstruction persists forever.

For $2\le t\le8$ the four-term minima are $16,24,24,32,32,40,40$. For $t\ge9$ the $k=3$ term is at most $32(t+5)/6\le8t$ for $t\ge10$, and equals $64$ at $t=9$. Thus the obstruction occurs by $8t$ for every $t\ge2$. The new endpoint is a multiple of eight, so the optimum just before it already supplies $F-1$ elements.

For $t=1$, the consecutive pairs $(1,2),(3,4),\ldots$ give the upper bound $\lceil N/2\rceil$, attained by the odds. Since $F=\lceil N/2\rceil+\lfloor N/8\rfloor$, the first failure is at $8$ and equality never returns.

The original upper-bound argument in the PR proves disjointness of the pairs below $6t$. The injection here uses the fact that their only collisions form triangles. [Our first note](https://github.com/juankysoriano/erdos-635-thresholds/releases/tag/v1.0.0) gives the arithmetic value of $\alpha(V)$ below $6t$.

## How to check the result

[FirstFailure.lean](FirstFailure.lean) proves the assertions in namespace `Thresholds.Window`. The open question uses the definitions in [Core635.lean](../lean/Core635.lean). The function `F` counts the two parts of the proposed set by the lemmas `base_card` and `block_card`. The declarations `window_iff`, `at_drop`, `first_drop_eight` and `eventual` cover the transition and its eventual form. [The build record](replay.txt) lists the dependencies on axioms.

From the repository root, using the pinned Lean and Mathlib versions, run

```sh
lake build
lake env lean -R first-failure -o .lake/build/lib/lean/FirstFailure.olean first-failure/FirstFailure.lean
lake env leanchecker --fresh -v FirstFailure
python3 -I -S first-failure/check.py
```

[The independent finite check](check.py) recomputes 1,824 prefix maxima for thresholds 1 to 24 and checks the label classes through $17t$ for thresholds up to 400. The code uses only the Python 3.10+ standard library.

The supplement uses the same [licenses and attribution](../NOTICE) as the two original notes. It was added after v1.0.0. The earlier release is unchanged.
