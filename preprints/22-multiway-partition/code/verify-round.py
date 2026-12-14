#!/usr/bin/env python3
"""Check the integer certificate in monotone-multiway-partition.tex using rational arithmetic only.

Run python3 verify-round.py from any directory. The optional argument is
a TeX source containing the marked table, as in a single-file manuscript.
"""
import re
import sys
from fractions import Fraction as Q
from pathlib import Path

N = 36
TARGET = Q(129989, 100000)


def check(test, message):
    if not test:
        raise ValueError(message)


def read_table(source, name, width):
    """Read an array with repeated blocks of width numeric fields."""
    start, end = "% begin " + name, "% end " + name
    check(source.count(start) == source.count(end) == 1,
          f"Expected one marked {name} table")
    block = source.split(start)[1].split(end)[0].strip()
    out = {}
    for line in block.splitlines():
        line = line.strip()
        check(line.endswith("\\\\"), f"Malformed {name} row {line}")
        cells = [c.strip() for c in line[:-2].split("&")]
        check(len(cells) % width == 0, f"Incomplete {name} row")
        check(all(re.fullmatch(r"[0-9]+", c) for c in cells),
              f"Noninteger in {name}")
        for i in range(0, len(cells), width):
            row = tuple(map(int, cells[i:i + width]))
            key = row[0] if width == 2 else row[:-1]
            check(key not in out, f"Repeated {name} entry {key}")
            out[key] = row[-1]
    return out


def clip(x):
    return max(0, min(1, x))


def rho(d, x):
    size = max(Q(d), x)
    return (N // size) * d + min(d, N % size)


def sigma(d, t, z):
    return d + ((N - z) // t) * min(d, t) + min(d, (N - z) % t)


def activation(h):
    """Upper bound obtained by truncating the series for minus log."""
    theta = Q(h, 100)
    a = (1 - 2 * theta) / (1 + 2 * theta)
    return 1 - 2 * theta - 2 * theta * sum(
        a ** (2 * j + 1) / (2 * j + 1) for j in range(14)
    )


def main(path):
    source = path.read_text(encoding="utf-8")
    b = read_table(source, "bcj", 2)
    cap = read_table(source, "caps", 2)
    w = read_table(source, "pairs", 4)
    a = read_table(source, "levels", 4)

    col = range(1, N + 1)
    active = sorted({t for t, s, h in w})
    check(all(j in col for j in b), "Invalid threshold index")
    check(all(0 < d <= N // 2 for d in cap), "Invalid budget index")
    check(all(0 < t <= N // 2 < s <= N and 0 < h <= 50
              for t, s, h in w), "Invalid pair parameters")
    check(all(d in cap and t in active and r in col
              for d, t, r in a), "Invalid level parameters")
    total = sum(b.values()) + sum(w.values())
    check(total == 10 ** 8, "Unexpected total weight")

    left = {(d, r): cap[d] - sum(a.get((d, t, r), 0) for t in active)
            for d in cap for r in col}
    check(min(left.values()) >= 0, "Level budget exceeded")

    # All changes of slope for the first comparison occur in this set.
    points = {Q(i, j) for i in range(N + 1) for j in col}
    for x in points:
        lhs = sum(v * clip(j - x) for j, v in b.items())
        rhs = sum(v * clip(rho(d, x) - r + 1) for (d, r), v in left.items())
        check(lhs <= rhs, f"First comparison failed at {x}")

    # The second difference is quadratic on each unit interval.
    for t in active:
        def gap(z):
            lhs = sum(v * clip(s - z) * (1 - Q(h, 100 * t) * (N + t - z))
                      for (tt, s, h), v in w.items() if tt == t)
            rhs = sum(v * clip(sigma(d, t, z) - r + 1)
                      for (d, tt, r), v in a.items() if tt == t)
            return lhs - rhs

        for i in range(N // 2, N):
            lo, mid, hi = [gap(Q(i) + shift) for shift in (0, Q(1, 2), 1)]
            # gap(i + u) = lo + linear*u + quad*u**2.
            quad = 2 * (lo + hi - 2 * mid)
            linear = hi - lo - quad
            upper = max(lo, hi)
            if quad < 0 and 0 < linear < -2 * quad:
                upper = max(upper, lo - linear ** 2 / (4 * quad))
            check(upper <= 0, f"Second comparison failed for {t} on cell {i}")

    # A nonincreasing price sequence is a nonnegative sum of prefixes.
    cost = [Q(0)] * (N + 1)
    for j, value in b.items():
        cost[j] += value
    for (t, s, h), value in w.items():
        g = activation(h)
        check(0 <= g <= 1, "Invalid activation coefficient")
        cost[t] += value * g
        cost[s] += value * (1 - g)
        for j in range(1, t + 1):
            cost[j] += Q(value * h, 100 * t)
    for d, value in cap.items():
        for j in range(1, d + 1):
            cost[j] += value
    ratios = [Q(N, j * total) * sum(cost[1:j + 1]) for j in col]
    bound = max(ratios)
    check(bound < TARGET, "Prefix comparison failed")
    rounded_up = -((-bound * 10 ** 9) // 1)
    print(f"Passed {len(points)} breakpoints, {len(active) * (N // 2)} "
          f"quadratic cells and {N} prefixes.")
    print(f"Rational upper bound {rounded_up}/1000000000 < {TARGET}.")


if __name__ == "__main__":
    check(len(sys.argv) <= 2, "Supply at most one TeX source path")
    main(Path(sys.argv[1]) if len(sys.argv) == 2
         else Path(__file__).resolve().parents[1] / "build" / "monotone-multiway-partition.tex")
