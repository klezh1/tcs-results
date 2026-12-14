# 11. Denominators of fractional covering numbers

[Sections](../README.md) · [Source](../build/fractional-cover-denominators.tex)

Constructs the fractional optimum and tests the denominator recurrence for the triple examples.

Run from this directory with Python 3.10 or later. Keep assertions enabled.

```sh
python3 -B -m unittest -v test_triple_cover
```

[triple_cover.py](triple_cover.py) · [test_triple_cover.py](test_triple_cover.py)

## A hypergraph with a large LP denominator

[triple_cover.py](triple_cover.py) constructs the two rational optimal
solutions on \(n=h+8\) triples. The checker uses only incidences,
feasibility on both sides, and equality of the two objectives. It does
not require an LP solver. For a 100-edge instance run

```python
from triple_cover import triples, check, denominators

h = 92
instance = triples(h)
value = check(instance)
assert value.denominator % denominators(h)[-1] == 0
assert value.denominator**2 > 2**len(instance.edges)
```

[The Lean theorem](../../../lean/Precision/Triple.lean) quantifies over all
\(n\ge14\) and also proves uniqueness of both fractional optima.
