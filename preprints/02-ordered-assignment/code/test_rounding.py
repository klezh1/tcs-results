"""Small exhaustive checks and exact independent price calculations."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random
import unittest
from unittest.mock import patch

import rounding as rr


def threshold_cost(entries, price):
    """Evaluate the Lovász extension by integrating successive nonempty layers."""
    columns = defaultdict(lambda: defaultdict(F))
    for i, t, weight in entries:
        columns[t][i] += weight
    total = F()
    for t, column in columns.items():
        previous = 0
        for level in sorted(set(column.values())):
            batch = {i for i, v in column.items() if v >= level}
            total += (level - previous) * price(t, batch)
            previous = level
    return total


def order_cost(assignment, price):
    batches = defaultdict(set)
    for i, t in assignment.items():
        batches[t].add(i)
    return sum(price(t, batch) for t, batch in batches.items())


def grouped(price, height, medians, sides):
    """Independent evaluation of the calendar prices used only in the proof."""
    def step(depth, batch):
        width = 2 ** max(0, height - depth - 1)
        groups = defaultdict(set)
        for i in batch:
            groups[medians[i] // width, sides[i]].add(i)
        return sum(price(cell * width + side * (width - 1), group)
                   for (cell, side), group in groups.items())
    return step


def fee(_date, batch):
    # Setup, overlapping coverage features and a truncated modular charge.
    return (3 * bool(batch) + 2 * bool(batch & {0, 1, 3, 7})
            + 3 * bool(batch & {1, 2, 4, 8}) + min(9, sum(1 + i % 4 for i in batch)))


def dense_fold(height, unit, row):
    """Construct every node from the leaves, independently of the XOR shortcut."""
    values = [2 * row.get(t, 0) for t in range(2**height)]
    median = next(t for t in range(len(values)) if sum(values[:t + 1]) >= unit)
    events = {}
    for level in range(height, -1, -1):
        for cell, v in enumerate(values):
            if v > unit:
                if cell != median // 2**(height - level):
                    raise AssertionError("a positive event is off the path")
                events[level] = v - unit
        values = [min(unit, a) + min(unit, b) for a, b in zip(values[::2], values[1::2])]
    return median, events


class Inputs(unittest.TestCase):
    def test_worked_example(self):
        windows = {"A": (2, 25), "B": (10, 20), "C": (20, 20)}
        orders = [(5, {"A"}, F(1, 4)), (5, {"A"}, F(1, 4)),
                  (20, {"A", "C"}, F(1, 2)), (20, {"C"}, F(1, 2)), (11, {"B"}, 1)]
        want = {"A": 10, "B": 10, "C": 20}
        self.assertEqual(rr.round_configurations(windows, iter(orders)), want)
        self.assertEqual(rr.round_configurations(windows, reversed(orders)), want)
        self.assertEqual(rr.round_marginals(windows, [
            ("A", 5, F(1, 2)), ("A", 20, F(1, 2)), ("C", 20, 1), ("B", 11, 1)
        ]), want)

    def test_empty_singleton_surplus_and_gaps(self):
        self.assertEqual(rr.round_marginals({}, []), {})
        self.assertEqual(rr.round_configurations({}, [(7, [], 5)]), {})
        self.assertEqual(rr.round_marginals({0: (0, 0)}, [(0, 0, 3)]), {0: 0})
        huge = 1 << 100000
        windows = {1: (huge, huge + 8), "x": (0, 10 * huge), None: (7, 9)}
        orders = [(huge + 5, {1}, 1), (9, {None}, 1),
                  (5, {"x"}, F(1, 2)), (huge + 1, {"x"}, 19)]
        self.assertEqual(rr.round_configurations(windows, orders), {1: huge, "x": 7, None: 7})
        self.assertEqual(rr.rounding_factor(0), 0)

    def test_validation(self):
        w = {"a": (2, 4)}
        for entries in ([], [("a", 3, F(3, 4))], [("a", 3, -1)], [("a", -1, 1)],
                        [("a", 2, 1), ("a", 5, 1)], [("unknown", 3, 1)]):
            with self.assertRaises(ValueError):
                rr.round_marginals(w, entries)
        for bad_window in [(-1, 0), (1, 0)]:
            with self.assertRaises(ValueError):
                rr.round_marginals({"a": bad_window}, [])
        for entries in [[("a", 3, 1.0)], [("a", 3, True)], [("a", 3.0, 1)]]:
            with self.assertRaises(TypeError):
                rr.round_marginals(w, entries)
        # Within one order, listing the same request twice does not double coverage.
        with self.assertRaises(ValueError):
            rr.round_configurations(w, [(3, ["a", "a"], F(1, 2))])
        with self.assertRaises(ValueError):
            rr.round_configurations({}, [(3, [], -1)])
        with self.assertRaises(ValueError):
            rr.rounding_factor(-1)

    def test_exact_tie_and_scaling(self):
        tiny = F(1, 2**2000 + 7)
        for offset, expected in [(0, 0), (tiny, 0), (-tiny, 1)]:
            weights = {0: F(1, 2) + offset, 1: F(1, 2) - offset}
            unit, kept = rr._trim(weights, "r")
            self.assertEqual(rr._fold(1, unit, kept)[0], expected)
            scaled = {t: v * 101 for t, v in kept.items()}
            h = rr._heights(2)
            self.assertEqual(rr._round_row(h, unit, kept), rr._round_row(h, unit * 101, scaled))


class Exhaustive(unittest.TestCase):
    def test_every_small_path(self):
        for h in range(5):
            for unit in range(1, 5):
                for dates in combinations_with_replacement(range(2**h), unit):
                    row = Counter(dates)
                    m, z = rr._fold(h, unit, row)
                    self.assertEqual((m, z), dense_fold(h, unit, row))
                    self.assertEqual(sum(z.values()), unit)
                    side = rr._right_endpoint(h, min(z), m)
                    for d in range(min(z), h + 3):
                        t = rr._recover(h, d, m, side)
                        self.assertTrue(dates[0] <= t <= dates[-1])
                    chosen = rr._round_row(rr._heights(2**h), unit, row)
                    self.assertTrue(dates[0] <= chosen <= dates[-1])

    def test_three_rows_three_dates_half_units(self):
        options = [((lo, hi), dates) for lo in range(3) for hi in range(lo, 3)
                   for dates in combinations_with_replacement(range(lo, hi + 1), 2)]
        for instance in product(options, repeat=3):
            windows = {i: w for i, (w, _) in enumerate(instance)}
            rows = [(i, t, F(1, 2)) for i, (_, dates) in enumerate(instance) for t in dates]
            z = rr.round_marginals(windows, rows)
            releases = {lo for lo, _ in windows.values()}
            for i, (lo, hi) in windows.items():
                self.assertTrue(lo <= z[i] <= hi and z[i] in releases)
            bound = rr.rounding_factor(len(releases)) * threshold_cost(rows, fee)
            self.assertLessEqual(order_cost(z, fee), bound)

    def test_every_small_ancestor_menu(self):
        for h in range(6):
            levels = (max(1, h) - 1).bit_length()
            units = 2 + 2 * levels
            for b in range(2**h):
                menu = {(b // 2**e + 1) * 2**e - 1 for e in range(h + 1)}
                for dates in combinations_with_replacement(sorted(menu), units):
                    t = rr._ancestor(h, levels, 1, b, Counter(dates))
                    self.assertIn(t, menu)

    def test_every_small_short_row(self):
        for h in range(4):
            for dates in combinations_with_replacement(range(2**h), h + 2):
                x = Counter(dates)
                t = rr._short(h, 1, x)
                # A singleton with two units or the cut of a full fork.
                if x[t] < 2:
                    self.assertGreater(t, 0)
                    half = t & -t
                    self.assertTrue(any(t - half <= u < t for u in dates))
                    self.assertTrue(any(t <= u < t + half for u in dates))

    def test_heights_and_factor(self):
        for releases in [1, 2, 3, 4, 5, 9, 17, 64, 256, 257, 65537, 2**7000]:
            h = rr._heights(releases)
            for count, height in [(releases, h.first), (h.first + 1, h.second),
                                  (h.second + 1, h.short), (max(1, h.second), h.levels)]:
                self.assertLessEqual(count, 2**height)
                self.assertLess(2**height, 2 * count)
            w = 0
            while h.first > 2**(2**w):
                w += 1
            self.assertLessEqual(rr.rounding_factor(releases), 128 * (w + 3))


class Branches(unittest.TestCase):
    def test_ancestor_routes_from_real_windows(self):
        # The last tuple records prefix (False) and suffix (True) removals.
        # An empty tuple means immediate service on the home boundary.
        cases = [
            (16, (0, 0, 1), 0, (True, True)),
            (16, (0, 6, 14), 7, (False, True)),
            (16, (0, 1, 4), 3, (True, False)),
            (256, (0, 1, 2), 1, (False, False)),
            (16, (2, 4, 5, 5, 6, 6, 6, 8, 11, 12, 15), 7, ()),
        ]
        for n, dates, answer, expected in cases:
            windows = {"row": (0, n - 1), **{t: (t, t) for t in range(n)}}
            rows = [("row", t, F(1, len(dates))) for t in dates] + [(t, t, 1) for t in range(n)]
            with patch.object(rr, "_residual", wraps=rr._residual) as remove, \
                    patch.object(rr, "_ancestor", wraps=rr._ancestor) as recurse:
                z = rr.round_marginals(windows, rows)
            self.assertEqual(z["row"], answer)
            self.assertEqual(recurse.call_count, len(expected) + 1)
            self.assertEqual(tuple(c.kwargs["reverse"] for c in remove.call_args_list), expected)

    def test_light_tie_fork_and_leaf(self):
        h = rr._heights(16)
        for dates, answer, full_leaf in [((0, 5, 9, 13, 14), 8, True),
                                        ((0, 9, 10, 12, 14), 8, False),
                                        ((2, 3, 4, 4, 6, 8, 10, 13), 7, True)]:
            with patch.object(rr, "_short", wraps=rr._short) as short:
                self.assertEqual(rr._round_row(h, len(dates), Counter(dates)), answer)
            short.assert_called_once()
            _, unit, y = short.call_args.args
            t = rr._short(h.short, unit, y)
            self.assertEqual(y.get(t, 0) >= 2 * unit, full_leaf)


class Prices(unittest.TestCase):
    def test_random_configurations(self):
        rng = Random(920046)
        for n in [1, 2, 3, 7, 16, 19, 31, 65, 130, 259] * 3:
            windows = {i: (i, rng.randrange(i, 2 * n)) for i in range(n)}
            orders = []
            for i, (lo, hi) in windows.items():
                denominator = rng.randrange(2, 8)
                for _ in range(denominator + rng.randrange(3)):
                    orders.append((rng.randint(lo, hi), [i], F(1, denominator)))
            for _ in range(n):
                t = rng.randrange(2 * n)
                eligible = [i for i, (l, r) in windows.items() if l <= t <= r]
                members = rng.sample(eligible, min(len(eligible), rng.randrange(2, 8)))
                orders.append((t, members, F(rng.randrange(5), rng.randrange(1, 11))))
            orders += orders[:2]
            rng.shuffle(orders)
            rows = [(i, t, w) for t, batch, w in orders for i in batch]
            z = rr.round_configurations(windows, orders)
            self.assertEqual(z, rr.round_marginals(windows, reversed(rows)))
            self.assertEqual(set(z), set(windows))
            for i, t in z.items():
                self.assertTrue(windows[i][0] <= t <= windows[i][1])
            marginal = threshold_cost(rows, fee)
            plan = sum(w * fee(t, set(batch)) for t, batch, w in orders)
            self.assertLessEqual(marginal, plan)
            self.assertLessEqual(order_cost(z, fee), rr.rounding_factor(n) * marginal)

    def test_each_fold_and_recursive_budget(self):
        rng = Random(101)
        for n in [1, 2, 4, 8, 16, 32, 64, 256, 8192]:
            h = rr._heights(n)
            medians, sides, pivots = {}, {}, {}
            original, first, light, hard = [], [], [], []
            light_orders, hard_orders, final = {}, {}, {}
            for i in range(100):
                unit = rng.randint(1, 19)
                x = Counter(rng.choices(range(n), k=unit))
                medians[i], a = rr._fold(h.first, unit, x)
                sides[i] = rr._right_endpoint(h.first, min(a), medians[i])
                pivots[i], b = rr._fold(h.second, unit, a)
                y, z = {}, Counter()
                for d, v in b.items():
                    if rr._right_endpoint(h.second, d, pivots[i]):
                        z[rr._recover(h.second, d, pivots[i], True)] += v
                    else:
                        y[d] = v
                for target, row in [(original, x), (first, a), (light, y), (hard, z)]:
                    target.extend((i, t, F(v, unit)) for t, v in row.items())
                if 2 * sum(y.values()) >= unit:
                    scaled = {d: 2 * (h.short + 2) * v for d, v in y.items()}
                    light_orders[i] = rr._short(h.short, unit, scaled)
                else:
                    scaled = {t: 2 * h.ancestor_units * v for t, v in z.items()}
                    hard_orders[i] = rr._ancestor(h.second, h.levels, unit, pivots[i], scaled)
                final[i] = rr._round_row(h, unit, x)
            g = grouped(fee, h.first, medians, sides)
            small = grouped(g, h.second, pivots, defaultdict(bool))
            c0, c1 = threshold_cost(original, fee), threshold_cost(first, g)
            c2, c3 = threshold_cost(light, small), threshold_cost(hard, g)
            p2, p3 = order_cost(light_orders, small), order_cost(hard_orders, g)
            self.assertLessEqual(c1, 8 * c0)
            self.assertLessEqual(c2, 4 * c1)
            self.assertLessEqual(c3, 2 * c1)
            self.assertLessEqual(p2, 2 * (h.short + 2) * c2)
            self.assertLessEqual(p3, 2 * h.ancestor_units * c3)
            self.assertLessEqual(order_cost(final, fee), p2 + p3)


if __name__ == "__main__":
    unittest.main()
