# 6. Sketching monotone submodular functions

[Sections](../README.md) · [Source](../build/monotone-submodular-sketches.tex)

The tests exercise two implementations of the price construction.

Run from this directory with Python 3.10 or later. Keep assertions enabled.

```sh
python3 -B -m unittest -v test_sketch
```

[sketch.py](sketch.py) · [test_sketch.py](test_sketch.py)

## Learning a cost function on every subset

[sketch.py](sketch.py) implements two algorithms in the
[monotone sketch draft](../monotone-submodular-sketches.pdf).
Both read a normalized monotone submodular function using an oracle.
The oracle receives an integer bit mask on the elements numbered
0 through n−1 and returns an integer or a Fraction. The code assumes
normalization and checks only the gains it observes. The caller must
supply a submodular function.

```python
from random import Random
from sketch import learn_linear, learn_prices

def fee(mask):
    return (5 if mask & 3 else 0) + (3 if mask & 6 else 0) + (4 if mask & 24 else 0)

s = learn_linear(5, fee, Random(3))
assert s(0b00111) == 8
assert s.queries <= 34 * 5 and s.entries <= 2 * 5

t = learn_prices(5, fee, 2, Random(10))
assert t.queries <= t.budget
assert all(t(m) <= fee(m) for m in range(32))
```

The objects contain only prices and run statistics. Evaluating them
needs no oracle. Both always return lower estimates. With independent
fair random bits, the simultaneous guarantee holds with probability
at least 1−1/n² for n≥2. A fixed seed makes one run reproducible.

* **learn_linear** implements the two-array construction in Section 6.
  It uses at most 34n queries and has distortion at most 18√n on success.
  It stops at 32n placement attempts.
* **learn_prices** implements the shared-prefix algorithm in Section 5.
  Its distortion is at most 256√(n/j) on success, for 1≤j≤n.
  The query cap includes singleton values and the suffix proposals.
  Increasing j can take exponentially more work. The large numerical
  constants come from a proof that covers every subset simultaneously.
  This is a reference implementation with exact coins.
* **truncated** records whether the run exhausted its cap before completing.
  On such a run the returned lower bounds are valid, and approximation
  quality may be poor. An uninterrupted run can also fail probabilistically.

Run all test suites with `python3 -B -m unittest -v`. The sketch tests
exhaust subsets of small coverage and matroid examples, check widely
separated rational prices, prohibit post-training queries and force
both termination guards with chosen bit sequences.
