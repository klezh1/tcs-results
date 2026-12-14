"""Exact primal and dual certificates for a sequence of 3-uniform hypergraphs.

Each tuple in edges is one triple of vertex indices. Every rational is
represented as a Fraction. Run this file directly for a few sizes.
"""

from fractions import Fraction as Q
from typing import NamedTuple


class Instance(NamedTuple):
    edges: tuple[tuple[int, ...], ...]
    vertex_cover: tuple[Q, ...]
    edge_matching: tuple[Q, ...]


def denominators(h: int) -> list[int]:
    """Compute D[0], ..., D[h] for the internal recurrence."""
    if type(h) is not int or h < 0:
        raise ValueError("h must be a nonnegative integer")
    d = [1] * min(h + 1, 3)
    for i in range(3, h + 1):
        d.append(d[i - 1] + d[i - 3])
    return d


def triples(h: int) -> Instance:
    """Return a hypergraph with h+8 edges, h+13 vertices, and both optima."""
    if type(h) is not int or h < 6:
        raise ValueError("h must be an integer of at least six")
    d = denominators(h)
    x = tuple((1 + Q((-1) ** (h + j) * d[j - 1], d[h])) / 3
              for j in range(1, h + 1))
    start = (Q(1, 3), Q(1, 3), Q(1, 3), Q(2, 3))
    p = (2 - x[-2] - x[-1]) / 3
    finish = (p, 1 - p - x[-1], 1 - p - x[-2], 1 - p)
    matching = start + x + finish
    cover = finish + x[::-1] + start + (Q(0),) * 5

    # The core is specified by listing incident edges at each old vertex.
    a, b, c, fourth = range(4)
    core = [a, b] + list(range(4, h + 4))
    s, q1, q2, q3 = range(h + 4, h + 8)
    rows = [(a, b, c), (a, fourth), (b, fourth), (c, fourth)]
    for j in range(1, h + 1):
        rows.append((core[j - 1], *core[j + 1:j + 3]))
    rows.extend([(s, q1, core[-1]), (s, q2, core[-2]),
                 (s, q3), (q1, q2, q3)])
    edges = [[] for _ in matching]
    for v, row in enumerate(rows):
        for i in row:
            edges[i].append(v)
    private = len(rows)
    for e in edges:
        if len(e) == 2:
            e.append(private)
            private += 1
    return Instance(tuple(map(tuple, edges)), cover, matching)


def check(instance: Instance) -> Q:
    """Verify validity and optimality using just the listed incidences."""
    edges, cover, matching = instance
    if any(t < 0 for t in (*cover, *matching)):
        raise ValueError("negative LP coordinate")
    if len(edges) != len(matching) or len(set(map(frozenset, edges))) != len(edges):
        raise ValueError("wrong counts or repeated edges")
    loads = [Q(0)] * len(cover)
    for e, weight in zip(edges, matching):
        if len(e) != 3 or len(set(e)) != 3 or not 0 <= min(e) <= max(e) < len(cover):
            raise ValueError("invalid triple")
        if sum(cover[i] for i in e) < 1:
            raise ValueError("uncovered edge")
        for v in e:
            loads[v] += weight
    if max(loads) > 1 or sum(cover) != sum(matching):
        raise ValueError("invalid matching or unequal objectives")
    return sum(matching)


if __name__ == "__main__":
    print("edges  vertices  reduced denominator  D[h]")
    for length in (6, 7, 12, 25, 50, 100, 250):
        example = triples(length)
        value = check(example)
        print(len(example.edges), len(example.vertex_cover),
              value.denominator, denominators(length)[-1])
