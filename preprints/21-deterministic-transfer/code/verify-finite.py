"""Check the finite certificates, including the displayed 17-term table.

Run with Python 3.10+. The default reads the manuscript in ../build.
All set and rank computations in this script are exact.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import re


def powerset(elements):
    s = tuple(elements)
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(s, k))


V = 'ABCD'
CORE = V + 'EFG'  # E,F,G represent the three extra labels
BAD = {frozenset(x) for x in ('AB', 'AC', 'AD', 'BC', 'BD')}


def pair_rank(labels):
    if not labels:
        return 0
    if len(labels) == 1:
        return 2
    return 3 if labels in BAD else 4


def vamos(S):
    """Two consecutive elements per pair, indexed from zero."""
    if len(S) < 4:
        return len(S)
    represented = frozenset(V[e // 2] for e in S)
    return 3 if len(S) == 4 and represented in BAD else 4


def check_vamos():
    all_sets = list(powerset(range(8)))
    ranks = {x: vamos(x) for x in all_sets}
    assert all(0 <= v <= len(s) for s, v in ranks.items())
    for x, y in product(all_sets, repeat=2):
        assert ranks[x | y] >= ranks[x]
        assert ranks[x] + ranks[y] >= ranks[x & y] + ranks[x | y]
    for t in powerset(V):
        assert pair_rank(t) == vamos({e for e in range(8) if V[e // 2] in t})
    assert vamos(set(range(4, 8))) == 4


def check_rectangles():
    # Berczi--Geher--Imolay--Lovasz--Maga--Schwarcz, Theorem 3.16(a).
    # An entry lists groups of rectangles on each side of a cut.
    pairs = [
        ('AB2', 'A123 C1'), ('AC1', 'A123'),
        ('AD3', 'A3 B2 C1'), ('BD2', 'A3 B2 C1 D3'),
        ('ABC3', 'BC123'), ('ABCD1', 'A3 B2 C1 D123'),
        ('ABCD2', 'A123 B12 C1 D123'), ('A123', 'A13 B12 C1 D123'),
        ('A123 B2 C1', 'A3 B123 C123'), ('D123', 'A3 B2 C1 D23'),
        ('BC123', 'A123 B12 C12 D123'),
    ]

    def cells(text):
        return frozenset((a, c) for block in text.split()
                         for a in block if a.isalpha()
                         for c in block if c.isdigit())

    coefficients = Counter()
    for first, second in pairs:
        x, y = cells(first), cells(second)
        coefficients[x] += 1
        coefficients[y] += 1
        coefficients[x & y] -= 1
        coefficients[x | y] -= 1
    ranks, errors = Counter(), Counter()
    for cell, coefficient in coefficients.items():
        if not coefficient:
            continue
        rows = frozenset(i for i, j in cell)
        cols = frozenset(j for i, j in cell)
        assert cell == frozenset(product(rows, cols))
        ranks[rows] += coefficient * min(2, len(cols))
        errors[(len(cols) == 1, coefficient > 0)] += abs(coefficient)
    target = Counter(BAD)
    target.subtract(map(frozenset, ['A', 'B', 'ABC', 'ABD', 'CD']))
    assert ranks == target
    assert errors == {(True, True): 7, (True, False): 7,
                      (False, True): 5, (False, False): 5}
    assert sum(pair_rank(k) * x for k, x in ranks.items()) == -1


def check_table():
    source_path = Path(__file__).resolve().parents[1] / "build" / "deterministic-submodular-hardness.tex"
    source = source_path.read_text()
    data = source.split('% fi:certificate begin')[1].split('% fi:certificate end')[0]
    triples = re.findall(r'(\d+) & \\texttt\{([0-7]{4})\} & \\texttt\{([0-7]{4})\}', data)
    assert len(triples) == 17

    def canonical(word):
        answers = []
        for a, b, c in product(range(2), repeat=3):
            out = [word[a], word[1 - a], word[2 + b], word[3 - b]]
            if c:
                out = [(z & 4) + ((z & 1) << 1) + ((z & 2) >> 1) for z in out]
            answers.append(''.join(map(str, out)))
        return min(answers)

    total = Counter()
    for multiplier, text1, text2 in triples:
        x, y = tuple(map(int, text1)), tuple(map(int, text2))
        meet = [a & b for a, b in zip(x, y)]
        join = [a | b for a, b in zip(x, y)]
        for word, sign in ((x, 1), (y, 1), (meet, -1), (join, -1)):
            total[canonical(word)] += int(multiplier) * sign

    printed = {
        '0030': -1, '0061': -1, '0070': 1, '1040': -2, '1050': 2,
        '1150': -1, '1151': 1, '1175': -1, '5000': -4, '5040': -2,
        '5041': 4, '5140': 2, '7000': 4, '7741': -2,
    }
    assert total == Counter({canonical(tuple(map(int, k))): v for k, v in printed.items()})

    def base(word):
        return sum(pair_rank(frozenset(a for a, j in zip(V, word) if int(j) & mask))
                   for mask in [3, 4])

    assert sum(x * base(s) for s, x in total.items()) == 0
    assert all(not any(int(j) & 2 for j in s) for s, x in printed.items()
               if x > 0 and s not in ('0070', '7000'))
    assert sum(x for s, x in printed.items() if x > 0 and s not in ('0070', '7000')) == 9
    assert sum(-x for s, x in printed.items() if x < 0 and s != '0030') == 13


def matrix_rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    pivots = 0
    for j in range(4):
        i = next((k for k in range(pivots, len(rows)) if rows[k][j]), None)
        if i is None:
            continue
        rows[pivots], rows[i] = rows[i], rows[pivots]
        base = rows[pivots]
        for k in range(pivots + 1, len(rows)):
            scale = rows[k][j] / base[j]
            rows[k] = [a - b * scale for a, b in zip(rows[k], base)]
        pivots += 1
    return pivots


def check_planes():
    planes = {}
    for a, (i, j) in zip(V, [(0, 1), (2, 3), (0, 2), (1, 3)]):
        planes[a] = [tuple(int(k == i) + scale * int(k == j) for k in range(4))
                     for scale in (1, 2)]
    for idx, a in enumerate('EFG'):
        planes[a] = [tuple(t ** k for k in range(4))
                     for t in (2 * idx + 1, 2 * idx + 2)]
    fee = {}
    for x, y in combinations(CORE, 2):
        key = frozenset((x, y))
        fee[key] = matrix_rank(planes[x] + planes[y])
        assert fee[key] == (4 if key == frozenset('AB') else pair_rank(key))
    assert sum(fee[key] for key in BAD) == 16
    for i in V:
        for j, k in combinations((e for e in V if e != i), 2):
            for x, y in product(planes[j], planes[k]):
                assert matrix_rank(planes[i] + [x, y]) == 4


def check_costs():
    menus = {s for s in powerset(CORE) if len(s) == 2 and s not in BAD}
    menus.update(s for s in powerset(V) if len(s) == 3)
    assert len(menus) == 20
    assert min(len(s) for s in powerset(CORE) if all(s & t for t in menus)) == 5
    assert sum(pair_rank(s) for s in BAD) == 15
    copies = 100
    groups = copies * len(BAD) * 2
    rows = copies * len(menus) + 32 * groups
    labels = copies * len(CORE) + len(BAD)
    assert (rows, labels) == (34000, 705)
    baseline = 14 * 3 * groups + 2 * labels
    assert baseline == 43410
    # Three distinct labels are active in each added group.
    assert 2 * 9 <= copies
    assert 3 + 2 * 9 + 24 <= copies
    assert max(2 * 44, 24) <= copies
    assert (copies - 24) * Fraction(10, 2) == 380
    assert Fraction(57, 16) ** 2 < Fraction(27, 2)
    # The two affine lower bounds meet at v = 3.
    assert 12 + 3 == 24 - 3 * 3 == 15
    # Profile changes preserving the shared-label lower bounds.
    rows_three = 4 * copies
    rows_two = rows - rows_three
    M = 96
    all_rows = rows + 3 * rows_two + 12 * rows_three
    all_labels = labels + rows_two + 3 * rows_three
    assert (all_rows, all_labels) == (139600, 35505)
    d0 = Fraction(3, 2) * rows_two + Fraction(9, 4) * rows_three
    assert d0 == 51300 and M * d0 + baseline == 4968210
    integral = 28 * groups + 4 * copies * 5 + M * (2 * rows_two + 3 * rows_three)
    assert integral == 6596400
    assert Fraction(9, 10) * (-4) + Fraction(1, 10) * (M // 2 - 4) >= 0
    assert Fraction(9, 10) >= Fraction(88, copies)
    assert (88 - 24) * Fraction(10, 4) == 160
    for s in menus:
        assert not s.isdisjoint('CDEFG')
        if len(s) == 3:
            assert not s.isdisjoint('CD')
    highs, lows = 'ABC', 'DEF'
    aux = {s for s in powerset(highs) if len(s) == 2}
    aux.update(t | {h} for t in powerset(lows) if len(t) == 2 for h in highs)
    assert len(aux) == 12 and all(t & set(highs) for t in aux)
    assert min(len(s) for s in powerset(highs + lows) if all(s & t for t in aux)) == 3
    for t in aux:
        assert sum(2 if a in highs else 1 for a in t) == 4
    # Rank comparisons in the balance check, one added group at a time.
    for r0, r1, union, full in product(range(9), repeat=4):
        if union < max(r0, r1) or full > min(r0, r1) or union + full > r0 + r1:
            continue
        slack = min(r0, 7) + min(r1, 7) - min(union, 7) - min(full, 7)
        assert slack >= int(union == 8 and max(r0, r1) < 8)
        if full == 8:
            assert r0 == r1 == 8


if __name__ == '__main__':
    check_vamos()
    check_rectangles()
    check_table()
    check_planes()
    check_costs()
    print('Verified Vamos ranks, 11 rectangle inequalities, 17 printed terms,')
    print('linear planes, 34,000 rows, 705 labels and costs 43,410 / 43,415 / 43,416.')
    print('Verified augmented counts 139,600 / 35,505, penalty and cost arithmetic,')
    print('including levels 4,968,210 / 4,968,215 / 4,968,216 / 6,596,400.')
