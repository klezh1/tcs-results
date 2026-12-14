# 13. Sparse binary determinants

[Sections](../README.md) · [Source](../build/sparse-binary-determinants.tex)

Checks the rational interpolation tables in the determinant argument.

Run from this directory with Python 3.10 or later. Keep assertions enabled.

```sh
python3 -B verify_interpolation.py
```

[verify_interpolation.py](verify_interpolation.py)

## Sparse determinant inequalities

The [script](verify_interpolation.py) checks the finite
tables of Section 2 in the [sparse determinant paper](../sparse-binary-determinants.pdf).
Each assertion uses rational interval endpoints computed from the
logarithm series. The decimal endpoints in the printed output are
for readability. The reduction of arbitrary degrees to these tables
and the rest of the argument are in the manuscript.
