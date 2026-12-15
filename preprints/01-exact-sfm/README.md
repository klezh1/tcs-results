# 1. Subquadratic value queries for exact submodular minimization

[Abstract and proof status](../../README.md#paper-1) · [PDF](subquadratic-submodular-minimization.pdf) · [LaTeX](build/subquadratic-submodular-minimization.tex) · [Lean](../../lean/docs/1.md) · [Python](code/README.md)

Start with the [proof outline](subquadratic-submodular-minimization.pdf#page=3) on pp. 3–6. The [policy construction](subquadratic-submodular-minimization.pdf#page=73) leads to [Theorem 19.2](subquadratic-submodular-minimization.pdf#page=76). The [Lean guide](../../lean/docs/1.md) explains the full query proof and the terminating search for finite comparison plans. The running-time bounds in Appendix A have written proofs only.

## Sections

| Page | Section |
|---:|---|
| [1](subquadratic-submodular-minimization.pdf#page=1) | 1 · The problem and the model |
| [3](subquadratic-submodular-minimization.pdf#page=3) | Guide to the proof |
| [7](subquadratic-submodular-minimization.pdf#page=7) | 2 · Prices, mixtures and four-corner queries |
| [10](subquadratic-submodular-minimization.pdf#page=10) | 3 · From a posterior argument to finite query trees |
| [13](subquadratic-submodular-minimization.pdf#page=13) | 4 · What a short list of width measurements controls |
| [15](subquadratic-submodular-minimization.pdf#page=15) | 5 · Sampling signed prices |
| [18](subquadratic-submodular-minimization.pdf#page=18) | 6 · What a query has to reveal |
| [21](subquadratic-submodular-minimization.pdf#page=21) | 7 · A calendar of probability changes |
| [25](subquadratic-submodular-minimization.pdf#page=25) | 8 · Information under a decreasing hidden event |
| [29](subquadratic-submodular-minimization.pdf#page=29) | 9 · Prices inside atoms and a single test for split slabs |
| [31](subquadratic-submodular-minimization.pdf#page=31) | 10 · Updating the center |
| [36](subquadratic-submodular-minimization.pdf#page=36) | 11 · From order slacks to measured mixed masses |
| [42](subquadratic-submodular-minimization.pdf#page=42) | 12 · The metrics used to pay for samples |
| [44](subquadratic-submodular-minimization.pdf#page=44) | 13 · Price records for changing centers |
| [48](subquadratic-submodular-minimization.pdf#page=48) | 14 · Measuring the base directions |
| [56](subquadratic-submodular-minimization.pdf#page=56) | 15 · Measurements for a sparse direction |
| [63](subquadratic-submodular-minimization.pdf#page=63) | 16 · What a sampled price reveals |
| [64](subquadratic-submodular-minimization.pdf#page=64) | 17 · Individual positions and the common slab centers |
| [70](subquadratic-submodular-minimization.pdf#page=70) | 18 · A common scale and the internal prices |
| [72](subquadratic-submodular-minimization.pdf#page=72) | 19 · Progress, stopping and the number of queries |
| [77](subquadratic-submodular-minimization.pdf#page=77) | A · Construction time and cost per run |
| [79](subquadratic-submodular-minimization.pdf#page=79) | References |

## Related papers

* [24. Submodular minimization with small integer values](../../preprints/24-bounded-integer-sfm/README.md) compares the lower-bound question for small integer ranges. The upper bound here is independent of that construction.

[All papers](../../README.md#papers) · [Next](../../preprints/02-ordered-assignment/README.md)
