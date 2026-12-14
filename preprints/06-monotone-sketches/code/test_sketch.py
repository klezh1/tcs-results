"""Reproducible checks for the two sketch constructions."""

import unittest
from fractions import Fraction
from random import Random

from sketch import (
    _ceil_log2, _reciprocal_bit_count, _scales, learn_linear, learn_prices,
)


class Meter:
    def __init__(self, n, function):
        self.n = n
        self.f = function
        self.calls = 0
        self.closed = False

    def __call__(self, mask):
        assert 0 < mask < 1 << self.n
        assert not self.closed, "post-training oracle call"
        self.calls += 1
        return self.f(mask)


def weighted_coverage(features):
    def fee(mask):
        return sum(w for subset, w in features if mask & subset)
    return fee


class ZeroCoins:
    def getrandbits(self, k):
        return 0


class BlockedCoins:
    def getrandbits(self, k):
        # n=16, K=4. A coin with b=2 is either promotion or bin selection.
        # Reuse the same bin. Once it is saturated we can force a failure.
        return (1 << k) - 1


class SketchTests(unittest.TestCase):
    def check_on_all(self, n, oracle, learner, constant, seed):
        meter = Meter(n, oracle)
        out = learner(n, meter, Random(seed))
        self.assertEqual(out.queries, meter.calls)
        self.assertLessEqual(out.queries, getattr(out, "budget", 34 * n))
        self.assertFalse(out.truncated)
        meter.closed = True
        for mask in range(1 << n):
            actual = oracle(mask)
            z = out(mask)
            self.assertLessEqual(0, z)
            self.assertLessEqual(z, actual)
            self.assertLessEqual(actual**2, constant**2 * n * z**2)
        self.assertEqual(out.queries, meter.calls)
        return out

    def test_dyadic_arithmetic(self):
        for a in range(1, 50):
            for b in range(1, 60):
                x = Fraction(a, b)
                r = _ceil_log2(x)
                self.assertTrue(Fraction(2)**(r-1) < x <= Fraction(2)**r)
                if x >= 1:
                    t = _reciprocal_bit_count(x)
                    self.assertTrue(2**t <= x < 2**(t+1))
        values = (0, 1, Fraction(3, 7), 2**1000, Fraction(1, 3**1000))
        scales = _scales(values)
        for d in scales:
            self.assertTrue(any(d / len(values) < v <= d for v in values))
        self.assertLessEqual(len(scales), 3 * len(values))

    def test_coverage_linear(self):
        rng = Random(150)
        for n in range(1, 12):
            for seed in range(10):
                features = [
                    (rng.randrange(1, 1 << n), Fraction(rng.randint(1, 91), rng.randint(1, 13)))
                    for _ in range(3 * n)
                ]
                s = self.check_on_all(n, weighted_coverage(features), learn_linear, 18, seed)
                self.assertLessEqual(s.entries, 2 * n)

    def test_matroid_linear(self):
        for n in range(1, 11):
            for k in range(n + 1):
                for h in (0, (1 << n) - 1, 0x155):
                    def fee(mask):
                        return min(mask.bit_count(), k, k // 3 + (mask & ~h).bit_count())
                    self.check_on_all(n, fee, learn_linear, 18, n + k)

    def test_prices_shared_prefix(self):
        f = weighted_coverage([(1, 1), (3, 2), (4, 3), (8, 4), (15, 3), (12, 9)])
        for j in (1, 2, 4):
            s = self.check_on_all(
                4, f, lambda n, meter, rng: learn_prices(n, meter, j, rng), 256, 20 + j,
            )
            self.assertLessEqual(s.entries, s.queries)
            for mask in range(16):
                self.assertLessEqual(j * f(mask)**2, 256**2 * 4 * s(mask)**2)
            for clause in s.supports:
                self.assertEqual(len({i for i, _ in clause}), len(clause))
                self.assertTrue(all(v > 0 for _, v in clause))

    def test_rare_prices(self):
        f = weighted_coverage([(1, 2**91), (9, Fraction(1, 2**80)),
                               (8, Fraction(1, 2**100)), (12, Fraction(3, 7))])
        self.check_on_all(4, f, learn_linear, 18, 22)
        self.check_on_all(4, f, lambda n, fee, rng: learn_prices(n, fee, 4, rng), 256, 22)

    def test_fail_safe(self):
        # An adversarial random tape need not certify approximation.
        # It must preserve the query cap and the lower-estimate guarantee.
        n = 16
        meter = Meter(n, lambda s: int(bool(s)))
        out = learn_linear(n, meter, BlockedCoins())
        self.assertTrue(out.truncated)
        self.assertEqual(out.attempts, 32 * n)
        self.assertEqual(out.queries, meter.calls)
        self.assertLessEqual(out.queries, 34 * n)
        self.assertLessEqual(out(65535), 1)
        # Force every proposal, which saturates the shared cap once K > 8.
        n = 65
        batch = learn_prices(n, int.bit_count, 1, ZeroCoins())
        self.assertTrue(batch.truncated)
        self.assertEqual(batch.queries, batch.budget)
        self.assertEqual(batch((1 << n) - 1), n)

    def test_validation(self):
        with self.assertRaises(ValueError):
            learn_linear(0, int.bit_count)
        with self.assertRaises(ValueError):
            learn_prices(2, int.bit_count, 3)
        with self.assertRaises(TypeError):
            learn_linear(1, lambda _: 0.5)
        with self.assertRaises(ValueError):
            learn_linear(1, lambda _: -1)
        for sketch in (learn_linear(1, int.bit_count), learn_prices(1, int.bit_count, 1)):
            for bad in (-1, 2, 3.0):
                with self.assertRaises(ValueError):
                    sketch(bad)


if __name__ == "__main__":
    unittest.main()
