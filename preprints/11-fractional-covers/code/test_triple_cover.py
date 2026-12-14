"""Check the identities and the combinatorics independently of an LP solver."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from unittest import TestCase

from triple_cover import check, denominators, triples


class TripleCoverTests(TestCase):
    def test_reduced_objective(self):
        for h in [*range(6, 121), 137, 201, 304, 500, 2000]:
            with self.subTest(h=h):
                example = triples(h)
                tau = check(example)
                d = denominators(h)[-1]
                self.assertEqual(9 * tau, 3*h + 29 + Q((-1)**(h+1), d))
                self.assertEqual((9 * tau).denominator, d)
                self.assertEqual(tau.denominator % d, 0)
                self.assertTrue(all(0 < x < 1 for x in example.edge_matching))
                self.assertEqual(example.vertex_cover.count(0), 5)

    def test_structure(self):
        for h in [6, 7, 8, 12, 50, 100, 501]:
            example = triples(h)
            self.assertEqual(len(example.edges), h + 8)
            self.assertEqual(len(example.vertex_cover), h + 13)
            degrees = Counter(v for e in example.edges for v in e)
            self.assertEqual(len(degrees), h + 13)
            self.assertEqual(max(degrees.values()), 3)
            pairs = Counter(pair for e in example.edges for pair in combinations(sorted(e), 2))
            self.assertEqual(max(pairs.values()), 1)
            adjacency = [set() for _ in degrees]
            for v, w in pairs:
                adjacency[v].add(w)
                adjacency[w].add(v)
            visited = {0}
            queue = [0]
            while queue:
                v = queue.pop()
                queue.extend(adjacency[v] - visited)
                visited.update(adjacency[v])
            self.assertEqual(visited, set(degrees))

    def test_break_certificate(self):
        example = triples(7)
        self.assertEqual(check(example), Q(451, 81))
        with self.assertRaises(ValueError):
            check(example._replace(edge_matching=(Q(0),) * 15))
        with self.assertRaises(ValueError):
            check(example._replace(vertex_cover=(Q(0),) * 20))
        with self.assertRaises(ValueError):
            triples(5)
