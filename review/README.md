# Replaying the result

Check [Note I](../paper/exact.pdf) against the original problem before looking at the code. The goal in [ExactRange.lean](../lean/ExactRange.lean) is the maximum over every admissible subset of the entire positive interval, under just two hypotheses, `1 ≤ t` and `N < 6*t`. The bridge uses the definitions of the [pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/635.lean#L38-L78). The Lean proof imports only Mathlib and this project's own modules.

## Proof map

| File | What to check |
|---|---|
| [Core635](../lean/Core635.lean) | The maximum is a supremum of cardinalities over the filtered power set of the positive interval. For positive thresholds, truncated subtraction in the other order cannot produce an edge. On positive evens, every odd divisor is below the threshold exactly when the largest one is. |
| [Sharp635](../lean/Sharp635.lean) | An odd label is assigned to each selected vertex outside the free set. The exceptional assignment sends 14u to 13u. The label is injective on each admissible set when 7N < 104t. |
| [SharpExample](../lean/SharpExample.lean) | At the first possible ratio, five evens need only four odd omissions. The finite cross check uses Lean's kernel on 729 possible labels. |
| [FreeBlock](../lean/FreeBlock.lean) | Each middle free vertex conflicts with its half. All low free vertices are compatible with every high vertex. |
| [HighEdges](../lean/HighEdges.lean) | Classify the two edge types above 4t. Define the common index set for the lower and upper bounds. |
| [HighMatching](../lean/HighMatching.lean) | A matching forces at least one omission per index. |
| [HighCover](../lean/HighCover.lean) | A cover of at most that size suffices. There is no search or large finite certificate in either of these steps. |
| [ExactRange](../lean/ExactRange.lean) | Simplify the interval counts by inclusion-exclusion. The intersection term is added before natural subtraction. |
| [Audit](../lean/Audit.lean) | Print the definitions, five conclusions and full axiom lists. |

## Full replay

Use Git, Lean with Lake and Python 3.10 or later. Run from the repository root. The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin the dependencies. On a clean checkout the following commands fetch the required Mathlib cache selectively.

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe cache get Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Lattice.Fold Mathlib.Order.Interval.Finset.Nat Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Finset.Sum
lake build
python3 -I -S review/check.py
lake env leanchecker --fresh -v Audit
```

The check script requires that Lean accept 363 for (90,512) and 28 for (8,40). It then requires Lean's specific rejection of 364 and 29. A failed compiler invocation on its own cannot satisfy the check. The replay starts with a fresh kernel environment and includes imported declarations. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

To compare the definitions independently, download the pinned statement to a temporary file. The script checks the file digest before comparing source text. It never executes that upstream file.

```sh
upstream=$(mktemp)
curl -fLsS https://raw.githubusercontent.com/google-deepmind/formal-conjectures/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/635.lean -o "$upstream"
python3 -I -S review/check.py --upstream "$upstream" --only-compare
```

## Finite checks and written estimates

```sh
python3 -I -S verify.py
python3 -I -S check_examples.py
python3 -I -S profile_bounds.py 1/7 --cutoff 65536 --exact
python3 -I -S period.py 4
```

The first checker builds the original graph via greatest common divisors and the smooth graphs via consecutive multiples. Its branch recursion tries including and excluding a selected vertex, with isolated and leaf cases removed first. At a leaf some optimum contains the leaf, since a chosen neighbor can be swapped for it. The upper block is also checked by repeated leaf deletion. A third count uses inclusion-exclusion over consecutive subpaths.

The [second note](../paper/profile.pdf) includes a proof of the uniform estimate and its arithmetic inputs. The finite regressions exercise identities in that proof. The constants, limits and infinite sums require reading the written argument. In particular the periodicity script deals only with the maximum on the free even vertices.

## Rebuilding the papers

The two papers use a shared layout. With Tectonic 0.17.0, run `cd paper`, then `tectonic --untrusted exact.tex` and `tectonic --untrusted profile.tex`. PDF metadata can change between builds. Compare the published PDFs to the release checksums before rebuilding.
