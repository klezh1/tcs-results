# Reproducibility

[All papers](../README.md) · [Lean build instructions](../lean/README.md)

## Manuscripts

Each preprint directory contains a PDF, standalone LaTeX source under `build/` and a section map. To typeset a paper, run `latexmk -pdf -halt-on-error *.tex` in its `build/` directory with a full TeX installation. This writes a new PDF alongside the source and leaves the distributed PDF unchanged.

## Integrity and examples

From the collection root, use Python 3.10 or later with assertions enabled. The first command verifies the [file checksums](SHA256SUMS), local links and [paper inventory](papers.json). The next two run examples for selected papers or the full suite.

```sh
python3 verification/check.py
python3 verification/check.py --only 2 6 11
python3 verification/check.py --tests
```

The optional tests comprise 23 scripts or test suites across 16 papers. [Paper 10](../preprints/10-valued-constraints/code/README.md) uses NumPy and SciPy. The other Python scripts use the standard library. The flow checks for [paper 16](../preprints/16-held-karp/code/README.md) can take several minutes.

## Formal statements

The [Lean project](../lean/README.md) pins Lean 4.36.0 and its dependencies. Its four libraries compiled with warnings treated as errors and passed a fresh kernel replay on 13 December 2026. The [statement check](../lean/Check.lean) lists selected theorems and their axiom dependencies. The [SFM audit](../lean/CheckSFM.lean) checks visible declarations in the imported SFM modules.

The results apply to those formal statements under their hypotheses. In particular, [paper 1](../lean/docs/1.md) requires `HasTraces`. The construction satisfying that premise remains a written argument.
