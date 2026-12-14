"""Deterministic rounding of a feasible submodular JRP plan.

The public entry points take sparse marginals or weighted configurations.
All computations use exact arithmetic. See README.md for the cost bound.
"""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Hashable, Iterable, Mapping
from fractions import Fraction
from math import lcm
from typing import NamedTuple, TypeVar

__all__ = ["round_marginals", "round_configurations", "rounding_factor"]

Request = TypeVar("Request", bound=Hashable)
Weight = int | Fraction
_Row = dict[int, int]  # date -> positive mass in units of 1/K


class _Heights(NamedTuple):
    first: int
    second: int
    short: int
    levels: int

    @property
    def ancestor_units(self) -> int:
        return 2 + 2 * self.levels


def _heights(count: int) -> _Heights:
    # n.bit_length() is ceil(log2(n+1)) for every nonnegative integer n.
    first = (max(1, count) - 1).bit_length()
    second = first.bit_length()
    return _Heights(first, second, second.bit_length(), (max(1, second) - 1).bit_length())


def _natural(n: int) -> None:
    if not isinstance(n, int) or isinstance(n, bool):
        raise TypeError("dates and counts must be integers")
    if n < 0:
        raise ValueError("dates and counts must be nonnegative")


def _weight(w: Weight) -> Fraction:
    if not isinstance(w, (int, Fraction)) or isinstance(w, bool):
        raise TypeError("weights must be exact integers or fractions.Fraction values")
    if w < 0:
        raise ValueError("weights must be nonnegative")
    return Fraction(w)


def rounding_factor(release_count: int) -> int:
    """Upper bound on the cost multiplier for this many distinct releases."""
    _natural(release_count)
    if not release_count:
        return 0
    h = _heights(release_count)
    return 8 * (8 * (h.short + 2) + 4 * h.ancestor_units)


def _trim(row: dict[int, Fraction], request: Hashable) -> tuple[int, _Row]:
    """Keep the first unit in date order, then clear just this row's denominators."""
    remaining = Fraction(1)
    kept = {}
    unit = 1
    for t in sorted(row):
        amount = min(row[t], remaining)
        kept[t] = amount
        unit = lcm(unit, amount.denominator)
        remaining -= amount
        if not remaining:
            break
    if remaining:
        raise ValueError(f"coverage below one for request {request!r}")
    return unit, {t: a.numerator * (unit // a.denominator) for t, a in kept.items()}


def _fold(height: int, unit: int, row: _Row) -> tuple[int, _Row]:
    """Read the doubled row's emissions along its first weighted median path."""
    prefix = 0
    for median in sorted(row):
        prefix += 2 * row[median]
        if prefix >= unit:
            break

    # The highest differing bit identifies the unique sibling containing t.
    sibling = [0] * height
    for t, amount in row.items():
        if t != median:
            sibling[height - (t ^ median).bit_length()] += 2 * amount

    child = 2 * row[median]
    depth = {}
    if child > unit:
        depth[height] = child - unit  # leaf excess has its own depth
    for d in reversed(range(height)):
        excess = min(unit, child) + min(unit, sibling[d]) - unit
        if excess > 0:
            depth[d] = excess
        child += sibling[d]
    assert sum(depth.values()) == unit
    return median, depth


def _right_endpoint(height: int, depth: int, median: int) -> bool:
    """Use the right endpoint exactly when the path continues to the left."""
    return depth < height and not (median & (1 << (height - depth - 1)))


def _recover(height: int, depth: int, median: int, right: bool) -> int:
    width = 1 << max(0, height - depth - 1)
    start = (median // width) * width
    return start + width - 1 if right else start


def _short(height: int, unit: int, row: _Row) -> int:
    """Find a full emission by descending past the lighter child of each fork."""
    start, mass = 0, sum(row.values())
    for bit in reversed(range(height)):
        cut = start + (1 << bit)
        left = sum(v for t, v in row.items() if start <= t < cut)
        right = mass - left
        if min(left, right) >= unit:
            return cut  # first date in the right child
        if left < unit:
            start, mass = cut, right
        else:
            mass = left
    assert mass >= 2 * unit
    return start


def _residual(row: _Row, unit: int, *, reverse: bool) -> _Row:
    """Discard one unit from the prefix (interiors) or suffix (boundaries)."""
    result = {}
    for t in sorted(row, reverse=reverse):
        take = min(unit, row[t])
        unit -= take
        if row[t] > take:
            result[t] = row[t] - take
    return result


def _ancestor(height: int, levels: int, unit: int, release: int, row: _Row) -> int:
    """Round a row on the menu of dyadic right endpoints containing release."""
    if levels == 0:
        # At most two dates, with at least two units in total.
        return min(t for t, v in row.items() if v >= unit)

    split = height // 2
    width = 1 << split
    home, local = divmod(release, width)
    interior, border = {}, {}
    for t, v in row.items():
        block, offset = divmod(t, width)
        if offset == width - 1:
            border[block] = v
        else:
            assert block == home
            interior[offset] = v

    # The next call needs 2*levels units after removing one residual cap.
    needed = (2 * levels + 1) * unit
    if sum(interior.values()) >= needed:
        y = _residual(interior, unit, reverse=False)
        return home * width + _ancestor(split, levels - 1, unit, local, y)
    if sum(border.values()) >= needed:
        y = _residual(border, unit, reverse=True)
        block = _ancestor(height - split, levels - 1, unit, home, y)
        return (block + 1) * width - 1
    # Each part has at least one unit, so the home boundary is affordable.
    assert min(sum(interior.values()), sum(border.values())) >= unit
    return (home + 1) * width - 1


def _round_row(h: _Heights, unit: int, row: _Row) -> int:
    median, depth = _fold(h.first, unit, row)
    side = _right_endpoint(h.first, min(depth), median)
    pivot, trace = _fold(h.second, unit, depth)

    light, hard = {}, {}
    for d, v in trace.items():
        if _right_endpoint(h.second, d, pivot):
            t = _recover(h.second, d, pivot, True)
            hard[t] = hard.get(t, 0) + v
        else:
            light[d] = v

    if 2 * sum(light.values()) >= unit:
        y = {d: 2 * (h.short + 2) * v for d, v in light.items()}
        d = _short(h.short, unit, y)
        chosen = _recover(h.second, d, pivot, False)
    else:
        y = {t: 2 * h.ancestor_units * v for t, v in hard.items()}
        chosen = _ancestor(h.second, h.levels, unit, pivot, y)
    assert chosen >= min(depth)
    return _recover(h.first, chosen, median, side)


def round_marginals(
    windows: Mapping[Request, tuple[int, int]],
    marginals: Iterable[tuple[Request, int, Weight]],
) -> dict[Request, int]:
    """Assign each request one date in its inclusive (release, deadline) window.

    Entries are (request, date, weight). Repetitions add. Each request needs
    at least one unit of total coverage, and all weights must be nonnegative.
    """
    for lo, hi in windows.values():
        _natural(lo)
        _natural(hi)
        if lo > hi:
            raise ValueError("a release exceeds its deadline")
    releases = sorted({lo for lo, _ in windows.values()})
    rows: dict[Request, dict[int, Fraction]] = {i: {} for i in windows}
    for i, t, w in marginals:
        _natural(t)
        amount = _weight(w)
        if i not in windows:
            raise ValueError(f"unknown request {i!r}")
        if not amount:
            continue
        lo, hi = windows[i]
        if not lo <= t <= hi:
            raise ValueError(f"positive service outside the window of request {i!r}")
        rank = bisect_right(releases, t) - 1
        rows[i][rank] = rows[i].get(rank, 0) + amount

    heights = _heights(len(releases))
    assigned = {}
    for i, row in rows.items():
        unit, kept = _trim(row, i)
        rank = _round_row(heights, unit, kept)
        assigned[i] = releases[rank]
    return assigned


def round_configurations(
    windows: Mapping[Request, tuple[int, int]],
    configurations: Iterable[tuple[int, Iterable[Request], Weight]],
) -> dict[Request, int]:
    """Round (date, requests, weight) orders. Each order's requests form a set."""
    def entries() -> Iterable[tuple[Request, int, Weight]]:
        for t, members, w in configurations:
            _natural(t)
            amount = _weight(w)
            for i in dict.fromkeys(members):
                yield i, t, amount

    return round_marginals(windows, entries())
