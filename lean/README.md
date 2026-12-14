# Lean proofs

[All papers](../README.md) · [Reproducibility](../verification/README.md)

The guides below identify the formal statements, their assumptions and the parts of each paper that use a written argument. No manuscript is formalized in full.

| No. | Proof guide | Verified statements |
|---:|---|---|
| 1 | [Exact submodular minimization](docs/1.md) | Query bound conditional on `HasTraces` |
| 2 | [Joint replenishment and facility location on lines and trees](docs/2.md) | Interval rounding, LP gap and oracle lower bound |
| 6 | [Sketching monotone submodular functions](docs/6.md) | Finite sketch and query lower bound |
| 8 | [Choosing between covering and packing](docs/8.md) | Two finite constructions from sign matrices |
| 11 | [Denominators of fractional covering numbers](docs/11.md) | Triple construction and denominator estimates |
| 13 | [Sparse binary determinants](docs/13.md) | Tangent inequalities, equality and degree irregularity |

## Building

The [toolchain](lean-toolchain) selects Lean 4.36.0. The [manifest](lake-manifest.json) pins dependencies. The repository omits build caches. The initial build needs those packages to be available. Run these commands in this directory.

```sh
lake --no-cache --wfail build
lake env lean -DwarningAsError=true Check.lean
lake env lean -DwarningAsError=true CheckSFM.lean
```

[Check.lean](Check.lean) inspects selected results for joint replenishment, price sketches, set cover, set packing, triples and determinants. [CheckSFM.lean](CheckSFM.lean) prints the conditional theorem and audits the declarations of all imported SFM modules. The only permitted foundational axioms in that audit are `propext`, `Classical.choice` and `Quot.sound`.

For a fresh kernel replay of any one library, run `lake env leanchecker --fresh --verbose SFM`, replacing `SFM` with `JRP`, `Sketch` or `Precision` as needed.
