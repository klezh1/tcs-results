"""Price sketches of a normalized monotone submodular function.

The oracle takes a nonnegative bit mask and returns an int or Fraction.
The bit in position i represents element i. The learned sketches do not
retain a reference to the oracle. No external packages are required.

The construction and bounds are in monotone-submodular-sketches.pdf.
"""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from random import Random
from typing import Protocol

Value = int | Fraction
Oracle = Callable[[int], Value]
Sparse = tuple[tuple[int, Value], ...]


class Bits(Protocol):
    """Random bits. The default source is Python's random.Random."""

    def getrandbits(self, k: int, /) -> int: ...


def _positions(mask: int, n: int) -> Iterator[int]:
    if type(mask) is not int or mask < 0 or mask.bit_length() > n:
        raise ValueError("subset mask outside the ground set")
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _size(n: int) -> None:
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")


def _call(oracle: Oracle, mask: int) -> Value:
    value = oracle(mask)
    if not isinstance(value, (int, Fraction)):
        raise TypeError("an oracle value must be an int or Fraction")
    if value < 0:
        raise ValueError("the fee is negative")
    return value


def _gain(value: Value, previous: Value, singleton: Value) -> Value:
    gain = value - previous
    if not 0 <= gain <= singleton:
        raise ValueError("marginal gain outside [0, singleton price]")
    return gain


def _ceil_log2(u: Value) -> int:
    """Return the least integer d with 2**d >= u > 0, exactly."""
    if u <= 0:
        raise ValueError("a positive ratio is required")
    a, b = u.numerator, u.denominator
    d = a.bit_length() - b.bit_length()
    return d + int((b << max(d, 0)) < (a << max(-d, 0)))


def _reciprocal_bit_count(x: Value) -> int:
    """For x >= 1 find b with 2**b <= x < 2**(b+1)."""
    if x < 1:
        raise ValueError("ratio below one")
    return -_ceil_log2(Fraction(1, x))


@dataclass(frozen=True)
class LinearSketch:
    """The maximum of the singleton envelope and one additive support."""

    singletons: tuple[Value, ...]
    weights: tuple[Fraction, ...]
    queries: int
    attempts: int
    truncated: bool

    def __call__(self, mask: int) -> Value:
        maximum: Value = 0
        price: Value = 0
        for i in _positions(mask, len(self.singletons)):
            maximum = max(maximum, self.singletons[i])
            price += self.weights[i]
        return max(maximum, price)

    @property
    def entries(self) -> int:
        return sum(x > 0 for x in self.singletons) + sum(x > 0 for x in self.weights)


def learn_linear(n: int, oracle: Oracle, rng: Bits | None = None) -> LinearSketch:
    """Learn with at most 34*n calls and at most 2*n stored nonzero prices.

    The result always underestimates f. For every admissible f, with
    probability >= 1-n**(-2) over independent fair bits it is within
    18*sqrt(n) on all sets. A fixed seed makes the experiment repeatable.
    The computation assumes f(0)=0. It only checks queried marginals.
    """
    _size(n)
    if rng is None:
        rng = Random()
    v = tuple(_call(oracle, 1 << i) for i in range(n))
    if n == 1:
        return LinearSketch(v, (Fraction(0),), 1, 0, False)
    log_k = ((n - 1).bit_length() + 1) // 2
    k = 1 << log_k
    bins = [0] * k
    prices: list[Value] = [0] * k
    reference = 0
    cost: Value = 0
    queries = n
    attempts = 0
    weights = [Fraction(0)] * n
    order = sorted((i for i in range(n) if v[i]), key=v.__getitem__)
    for i in order:
        bit = 1 << i
        if attempts == 32 * n:
            return LinearSketch(v, tuple(weights), queries, attempts, True)
        nxt = _call(oracle, reference | bit)
        queries += 1
        lam = _gain(nxt, cost, v[i])
        # Smallest dyadic power >= v_i/(K*lambda_i), capped at one.
        b = 0 if lam * k <= v[i] else _reciprocal_bit_count(Fraction(lam * k, v[i]))
        while True:
            if attempts == 32 * n:
                return LinearSketch(v, tuple(weights), queries, attempts, True)
            attempts += 1
            if b == 0 or rng.getrandbits(b) == 0:
                cost = nxt
                reference |= bit
                break
            j = rng.getrandbits(log_k)
            new = _call(oracle, bins[j] | bit)
            queries += 1
            mu = _gain(new, prices[j], v[i])
            if 2 * mu >= lam:
                weights[i] = Fraction(mu, k)
                prices[j] = new
                bins[j] |= bit
                break
    return LinearSketch(v, tuple(weights), queries, attempts, False)


@dataclass(frozen=True)
class SparseSketch:
    """Each support is a list of (element, price) pairs with positive price."""

    singletons: tuple[Value, ...]
    supports: tuple[Sparse, ...]
    queries: int
    budget: int
    truncated: bool

    def __call__(self, mask: int) -> Value:
        best = max((self.singletons[i] for i in _positions(mask, len(self.singletons))),
                   default=0)
        for clause in self.supports:
            best = max(best, sum(w for i, w in clause if mask & (1 << i)))
        return best

    @property
    def entries(self) -> int:
        return sum(x > 0 for x in self.singletons) + sum(map(len, self.supports))


def _scales(values: tuple[Value, ...]) -> list[Fraction]:
    """All powers of two D with D/n < v_i <= D for at least one i."""
    exponents: set[int] = set()
    n = len(values)
    for v in values:
        if v > 0:
            exponents.update(range(_ceil_log2(v), _ceil_log2(n * v)))
    return [Fraction(2) ** x for x in sorted(exponents)]


def learn_prices(n: int, oracle: Oracle, j: int, rng: Bits | None = None) -> SparseSketch:
    """Shared-prefix construction, with the paper's conservative constants.

    For every integer 1 <= j <= n the result is a lower estimate, with
    simultaneous distortion at most 256*sqrt(n/j) with probability
    >= 1-n**(-2). Resource use grows exponentially in j. The sampler
    uses exact dyadic coins. The sketch contains no oracle or input cache.
    """
    _size(n)
    if type(j) is not int or not 1 <= j <= n:
        raise ValueError("j must be an integer from 1 through n")
    if rng is None:
        rng = Random()
    v = tuple(_call(oracle, 1 << i) for i in range(n))
    if n == 1 or not any(v):
        return SparseSketch(v, (), n, n, False)
    order = sorted((i for i in range(n) if v[i]), key=v.__getitem__)
    sorted_v = [v[i] for i in order]
    log_k = (_ceil_log2(Fraction(n, j)) + 1) // 2
    k = 1 << log_k
    passes = 256 * (1 << j) * k * j * (2 * n - 1).bit_length()
    budget = n + 4 * (2 + (j - 1).bit_length()) * passes * n // k

    # Prefix and suffix cutoffs in singleton order. When j <= 3 the
    # base passes alone supply every prefix, with no fresh suffixes.
    suffixes = []
    if j > 3:
        for d in _scales(v):
            left = bisect_right(sorted_v, 3 * d / j)
            right = bisect_right(sorted_v, d)
            if left < right:
                suffixes.append((left, right, d))
    clauses: dict[Sparse, None] = {}
    queries = n

    def save(entries: list[tuple[int, Value]]) -> None:
        # Singleton vectors are already present and dominate shorter clauses.
        if len(entries) > 1:
            clauses[tuple(entries)] = None

    def finish(aborted: bool) -> SparseSketch:
        return SparseSketch(v, tuple(clauses), queries, budget, aborted)

    for _ in range(passes):
        mask = 0
        value: Value = 0
        accepted: list[tuple[int, Value]] = []
        positions: list[int] = []
        states: list[tuple[int, Value]] = [(0, 0)]
        for pos, i in enumerate(order):
            if log_k and rng.getrandbits(log_k):
                continue
            if queries == budget:
                return finish(True)
            mask |= 1 << i
            old = value
            value = _call(oracle, mask)
            queries += 1
            mu = _gain(value, old, v[i])
            if mu:
                accepted.append((i, mu))
            if suffixes:
                positions.append(pos)
                states.append((mask, value))
        save(accepted)
        for left, right, d in suffixes:
            mask, value = states[bisect_right(positions, left - 1)]
            accepted = []
            for pos in range(left, right):
                if log_k and rng.getrandbits(log_k):
                    continue
                if queries == budget:
                    return finish(True)
                i = order[pos]
                nxt = _call(oracle, mask | (1 << i))
                queries += 1
                mu = _gain(nxt, value, v[i])
                # Conditional on a proposal, accept with probability the
                # largest power of two <= min(1, 3D/(j*mu)).
                if j * mu > 3 * d:
                    tossed = _ceil_log2(Fraction(j * mu, 3 * d))
                    if rng.getrandbits(tossed):
                        continue
                mask |= 1 << i
                value = nxt
                if mu:
                    accepted.append((i, mu))
            save(accepted)
    return finish(False)
