# 2. Joint replenishment and facility location on lines and trees

[Sections](../README.md) · [Source](../build/ordered-submodular-assignment.tex)

The coefficient script checks numerical inequalities for the sharper rounding bound. The separate reference implementation below uses a conservative factor.

Run from this directory with Python 3.10 or later. Keep assertions enabled.

```sh
python3 -B calendar-coefficients.py
python3 -B -m unittest -v test_rounding
```

[calendar-coefficients.py](calendar-coefficients.py) · [rounding.py](rounding.py) · [test_rounding.py](test_rounding.py)

## Cost-oblivious rounding for interval requests

[`rounding.py`](rounding.py) takes a feasible fractional schedule and returns
one service date per request. Requests with the same returned date form one
order. The algorithm is deterministic, uses only the Python 3.10+ standard
library, and makes **zero cost queries**. The caller supplies the plan.

## Worked example

Run this from the directory containing `rounding.py`.

```python
from fractions import Fraction as F
from rounding import round_configurations, round_marginals, rounding_factor

windows = {"A": (2, 25), "B": (10, 20), "C": (20, 20)}
orders = [
    (5, {"A"}, F(1, 4)),
    (5, {"A"}, F(1, 4)),
    (20, {"A", "C"}, F(1, 2)),
    (20, {"C"}, F(1, 2)),
    (11, {"B"}, 1),
]
z = round_configurations(windows, orders)
assert z == {"A": 10, "B": 10, "C": 20}

entries = [
    ("A", 5, F(1, 2)), ("A", 20, F(1, 2)),
    ("B", 11, 1), ("C", 20, 1),
]
assert round_marginals(windows, entries) == z
assert rounding_factor(len({lo for lo, hi in windows.values()})) == 384
```

The retained dates are 2, 10 and 20. A has half a unit at each of ranks
0 and 2. Its lower weighted median is rank 0. The first split emits a
unit, and the right endpoint of its left child is rank 1. This puts A
and B together on day 10. The interval model permits that choice even
though A had no fractional mass there. With a unit charge for each
nonempty order, the given configuration list costs 5/2 and the output
costs 2.

## Inputs

- `windows` maps arbitrary hashable request IDs to inclusive integer pairs
  `(release, deadline)`. Dates are nonnegative, may start at zero, and may
  have arbitrarily large gaps.
- `round_marginals(windows, entries)` reads an iterable of
  `(request, date, weight)` triples.
- `round_configurations(windows, orders)` reads an iterable of
  `(date, requests, weight)` triples. Each order uses set semantics for
  its members. Repeated orders add their weights, including orders on the
  same date. A generator works for either API.
- Use nonnegative `int` or `fractions.Fraction` weights. For example,
  `F(1, 10)` is exact. Floats and booleans are rejected. Positive mass
  must lie in the request's window. Zero weights make no contribution.
  Coverage must reach at least one per request. Surplus is allowed.
- Unknown IDs, reversed windows, negative numbers, insufficient coverage
  and out-of-window positive service raise `ValueError`. Invalid numeric
  types raise `TypeError`. The empty instance returns `{}`.

## Guarantee

Assume a common normalized, monotone, submodular order price $f$ on
sets of requests. Let $x_{it}$ be the supplied marginal, or the sum of
the weights of configurations containing request $i$ on date $t$.
Write

$$
  L(x)=\sum_t\int_0^\infty f(\{i:x_{it}\ge u\})\,du .
$$

For $r>0$ distinct release dates, put

$$
  h=\lceil\log_2 r\rceil,\qquad H=\lceil\log_2(h+1)\rceil,\qquad
  s=\lceil\log_2(H+1)\rceil,\qquad
  p=\lceil\log_2\max(1,H)\rceil.
$$

`rounding_factor(r)` returns the following conservative factor for the
chosen heights. It returns zero for the empty instance.

$$
  F(r)=8\big[8(s+2)+4(2+2p)\big],\qquad
  \sum_t f(\{i:z_i=t\})\le F(r) L(x).
$$

For configurations of weight $a_j$ and request set $W_j$, threshold
subadditivity gives $L(x)\le\sum_j a_j f(W_j)$. Thus the same multiplier
applies directly to the supplied plan. If $r\le 2^{2^{2^w}}$ for a
nonnegative integer $w$, then $h\le 2^{2^w}$, $H\le 2^w+1$,
$s\le w+2$, and $p\le w+1$, so $F(r)\le128(w+3)$.
The number of releases is bounded by the smaller of the request count and
the number of available integer dates.

## How the implementation follows the proof

The [Lean development](../../../lean/JRP/Upper.lean) proves existence and
cost bounds for the construction with rational prices. This Python
reference implements the choices directly. Its source is tested separately
and has not been formally verified. It uses the smallest sufficient
dyadic heights in each call. Padding has zero mass.

1. **Compression and trimming.** As in [Project](../../../lean/JRP/Upper/Project.lean)
   and [General](../../../lean/JRP/Upper/General.lean), move each occupied date to
   the last release weakly before it, merge coincident entries, and keep
   the earliest unit per row. The row's own release bounds the move.
   Neither merging nor trimming increases the threshold price. Clear the
   retained denominators to integers with unit $K$. Using a different
   $K$ per row gives exactly the same decisions as scaling to any common
   multiple, since every comparison and operation scales with the row.
2. **Median paths.** [Paths](../../../lean/JRP/Upper/Paths.lean) doubles a unit
   row and picks the first prefix reaching $K$. Each cell missing this
   median has doubled mass at most $K$, so only the median path emits.
   At each split with doubled child masses $a,b$, the emission is
   $\max(0,\min(K,a)+\min(K,b)-K)$. The median leaf separately emits
   $\max(0,2x_m-K)$ in integer units. These emissions sum to $K$.
   `_fold` locates each sibling by the highest differing bit of the date
   and median, avoiding a materialized tree.
3. **First fold.** The first positive depth fixes the side used by
   [Release](../../../lean/JRP/Upper/Release.lean). If the path continues left,
   take right endpoints of later path children. Otherwise take left
   endpoints. The positive sibling and the median bracket every lifted
   date. Depth $d$ uses child width $2^{\max(0,h-d-1)}$, so the leaf
   and any deeper padding yield the median. The grouped price of this
   first depth calendar is at most $8L(x)$.
4. **Second fold.** Repeat on the depth calendar. As in
   [Folds](../../../lean/JRP/Upper/Folds.lean), assign internal emissions whose
   paths continue left to the child's right endpoint on the ancestor
   menu. The remaining emissions, including the leaf, stay on the
   light depth calendar. Each row follows its heavier part, with ties
   going to light. The [light budget](../../../lean/JRP/Upper/DepthPrice.lean)
   is at most 4 times the first calendar price. The
   [ancestor budget](../../../lean/JRP/Upper/HardPrice.lean) is at most twice
   that price.
5. **Light rows.** Scale by $2(s+2)$ and apply
   [Short](../../../lean/JRP/Upper/Short.lean). Stop at the cut when both
   children have a unit. Otherwise descend through the heavier child.
   Each such step loses less than a unit, leaving at least two at a leaf.
   Lift to the left endpoint on the second path.
6. **Ancestor rows.** Scale by $2(2+2p)$ and apply
   [Ancestor](../../../lean/JRP/Upper/Ancestor.lean). The menu for the second
   median $b$ consists of right endpoints of dyadic cells containing $b$.
   At current height $a$, split the dates into blocks of width
   $2^{\lfloor a/2\rfloor}$. With $j>0$ recursion levels left,
   prefer a block interior holding at least $2j+1$ units, remove one
   from its prefix and recurse inside that block. Otherwise use the
   sequence of block endpoints if its total meets the same threshold,
   removing one unit from its suffix. If neither qualifies,
   both have at least one unit and the home boundary suffices.
   Width-one blocks consist solely of boundaries. At level zero the first
   date with a unit suffices. Lift through the recursive blocks and then
   the first median path.

The price of the light result is at most $8(s+2)$ times the first
calendar price and the ancestor result costs at most $4(2+2p)$ times
that price. Subadditivity permits all coincident orders to merge.

## Resources and checks

With $n$ requests and $M$ sparse input records including all listed
memberships, the algorithm uses $O((n+M)\log(2+r))$ arithmetic and
comparison operations under ordinary hash-table assumptions, and
$O(n+M)$ stored numbers and references. This operation count treats
rational arithmetic, GCD and LCM as primitives. Each row has at
most $r$ compressed entries.
Sorting those entries and traversing $h+1$ path nodes dominate the
smaller depth calendars. Only one ancestor branch is followed per row.
The largest date affects integer bit lengths, never a scan length.
Denominator bit lengths are bounded by the sum of the input denominator
bit lengths for the row. Exact arithmetic costs depend on these sizes.

Run the checks from this directory with

```sh
python3 -B -m unittest -v test_rounding
```

The tests compare paths to a dense tree, exhaust small windows and
ancestor menus, check direct service and both recursive branches, and
compute exact threshold prices for randomized plans and intermediate
budgets. All fee evaluations live in [test_rounding.py](test_rounding.py).
