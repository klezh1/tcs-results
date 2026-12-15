# Algorithms and discrete optimization

**Research drafts · December 2026** · [Papers](#papers) · [Extras](#extras) · [Lean proofs](lean/README.md)

How much information does an algorithm need to recover an integral solution? The papers approach this question through value queries, approximation algorithms and the precision of convex relaxations. A related group studies how the arithmetic of incidence matrices constrains fractional optima.

**[Paper 1](#paper-1) has a complete Lean proof of its main theorem.** The proof covers the worst-case query bound, the success probability on every input and termination of the search for query plans. Five other papers include partial Lean proofs. The remaining 18 have written proofs only. Python checks cover examples, certificates or source files.

**AI Methodology**: Almost all insights can be attributed to AI. In particular, papers 1 to 24 were discovered, reviewed, and partially formalized in a single GPT 6.3 Astra persistent session across December 12-13, 2026 with minimal human intervention. The full Lean proof of Paper 1’s main theorem was completed on December 14. In November 2026, the repository owner and GPT 6 Astra obtained an $\Omega(\log^* N)$ lower bound and an $O(\log\log\log N)$ upper bound for the approximation ratio of [submodular joint replenishment](#paper-2), where $N$ is equal to the minimum of request and date counts. The [Ramsey proof](extras/ramsey-lower-bound/ramsey-lower-bound.pdf) gives a human-developed and simplified presentation of the original lower bound. Several sessions of 16-agent teams of GPT 6.2 Astra and Gemini 4 Carbon, as well as the repository owner, continued to study this problem but did not make further progress, though nonetheless context and findings from these sessions may have accelerated the discovery of this repository's results. **The repository owner does not claim credit.**

## Papers

Select a title for its abstract and formalization status. Each PDF contains the full manuscript.

| No. | Paper | Proof status | PDF |
| ---: | --- | --- | ---: |
| 1 | [Exact submodular minimization](#paper-1) | [Main theorem fully formalized in Lean](lean/docs/1.md) | [79 pp.](preprints/01-exact-sfm/subquadratic-submodular-minimization.pdf) |
| 2 | [Joint replenishment and facility location on lines and trees](#paper-2) | [Partial in Lean](lean/docs/2.md) | [42 pp.](preprints/02-ordered-assignment/ordered-submodular-assignment.pdf) |
| 3 | [Assignment with explicit fees](#paper-3) | Written only | [45 pp.](preprints/03-explicit-assignment/explicit-submodular-assignment.pdf) |
| 4 | [Integral recovery with a small LP gap](#paper-4) | Written only | [38 pp.](preprints/04-rank-cost-recovery/rank-cost-recovery.pdf) |
| 5 | [Estimating nonnegative submodular functions](#paper-5) | Written only | [26 pp.](preprints/05-nonnegative-estimates/nonnegative-submodular-estimates.pdf) |
| 6 | [Sketching monotone submodular functions](#paper-6) | [Partial in Lean](lean/docs/6.md) | [24 pp.](preprints/06-monotone-sketches/monotone-submodular-sketches.pdf) |
| 7 | [Vertex cover under lift hierarchies](#paper-7) | Written only | [39 pp.](preprints/07-vertex-cover-hierarchies/vertex-cover-hierarchies.pdf) |
| 8 | [Choosing between covering and packing](#paper-8) | [Partial in Lean](lean/docs/8.md) | [23 pp.](preprints/08-cover-or-pack/cover-or-pack.pdf) |
| 9 | [Precision of fractional coloring](#paper-9) | Written only | [24 pp.](preprints/09-fractional-coloring/fractional-coloring.pdf) |
| 10 | [Valued constraints above the basic LP](#paper-10) | Written only | [27 pp.](preprints/10-valued-constraints/basic-lp-valued-constraints.pdf) |
| 11 | [Denominators of fractional covering numbers](#paper-11) | [Partial in Lean](lean/docs/11.md) | [20 pp.](preprints/11-fractional-covers/fractional-cover-denominators.pdf) |
| 12 | [Denominators and faces of the metric polytope](#paper-12) | Written only | [21 pp.](preprints/12-metric-polytope/metric-polytope.pdf) |
| 13 | [Sparse binary determinants](#paper-13) | [Partial in Lean](lean/docs/13.md) | [16 pp.](preprints/13-sparse-determinants/sparse-binary-determinants.pdf) |
| 14 | [Set cover with two incidence bounds](#paper-14) | Written only | [18 pp.](preprints/14-set-cover/set-cover-size-and-frequency.pdf) |
| 15 | [Two-to-one games](#paper-15) | Written only | [11 pp.](preprints/15-two-to-one-games/polynomial-alphabet-two-to-one-games.pdf) |
| 16 | [Tour recovery in the Held–Karp relaxation](#paper-16) | Written only | [18 pp.](preprints/16-held-karp/subtour-polytope.pdf) |
| 17 | [Vertex cover at the Lovász theta bound](#paper-17) | Written only | [20 pp.](preprints/17-theta/vertex-cover-theta.pdf) |
| 18 | [Symmetric submodular sketches](#paper-18) | Written only | [19 pp.](preprints/18-symmetric-sketches/symmetric-submodular-sketches.pdf) |
| 19 | [Threshold rank and game approximation](#paper-19) | Written only | [55 pp.](preprints/19-threshold-rank/threshold-rank-and-games.pdf) |
| 20 | [Optimal oracle approximation for fixed menus](#paper-20) | Written only | [23 pp.](preprints/20-fixed-menus/fixed-menu-assignment.pdf) |
| 21 | [Deterministic hardness for allocation and facility location](#paper-21) | Written only | [54 pp.](preprints/21-deterministic-transfer/deterministic-submodular-hardness.pdf) |
| 22 | [Monotone multiway partition](#paper-22) | Written only | [30 pp.](preprints/22-multiway-partition/monotone-multiway-partition.pdf) |
| 23 | [Facility location with explicit costs](#paper-23) | Written only | [24 pp.](preprints/23-facility-location/explicit-facility-location.pdf) |
| 24 | [Submodular minimization with small integer values](#paper-24) | Written only | [11 pp.](preprints/24-bounded-integer-sfm/bounded-value-submodular-minimization.pdf) |

## Extras

| Title | Scope | Files |
| --- | --- | --- |
| [A Ramsey lower bound for offline submodular joint replenishment](extras/ramsey-lower-bound/ramsey-lower-bound.pdf) | A self-contained proof of the $\Omega(\log^*(n+T))$ value-oracle lower bound. | [PDF, 3 pp.](extras/ramsey-lower-bound/ramsey-lower-bound.pdf) · [LaTeX](extras/ramsey-lower-bound/ramsey-lower-bound.tex) |
| [Pricing and precision in discrete optimization](extras/pricing-and-precision/pricing-and-precision.pdf) | A technical exposition of recovery from accurate relaxations, with proofs of a query bound from additive prices and a posterior movement inequality for minimization. | [PDF, 16 pp.](extras/pricing-and-precision/pricing-and-precision.pdf) · [LaTeX](extras/pricing-and-precision/pricing-and-precision.tex) |

## Abstracts and formalization

### Paper 1

**Subquadratic value queries for exact submodular minimization**

[PDF](preprints/01-exact-sfm/subquadratic-submodular-minimization.pdf) · [LaTeX](preprints/01-exact-sfm/build/subquadratic-submodular-minimization.tex) · [Sections](preprints/01-exact-sfm/README.md) · [Lean](lean/docs/1.md) · [Python](preprints/01-exact-sfm/code/README.md) · [Back to list](#papers)

**Abstract.** How many evaluations does it take to minimize a real-valued submodular function on $n$ elements? The proposed randomized algorithm uses $O(n^{1.999999})$ value queries and finds an exact minimizer with probability at least $2/3$ on every input. Computation between queries is unrestricted. The proof tracks a hidden minimizer under a finite prior, reuses measurements as the posterior changes, and removes the prior by a finite comparison argument.

**Formalization.** The Lean proof of [Theorem 19.2](lean/docs/1.md) is complete, including measurement reuse and the removal of the prior. For every sufficiently large ground set, [`SFM.subquadratic_fair_bits`](lean/SFM/FairBits.lean) gives a family of query plans indexed by fair bit strings, chosen before seeing the input. Every execution makes at most $\lceil n^{1.999999}\rceil$ calls. For each real-valued submodular function, at least two thirds of the strings return an exact minimizer. Lean also proves that the search for these plans terminates. Appendix A’s bounds on setup time, storage and computation between queries have written proofs only.

**Checks completed December 14, 2026.** The proof passed a [fresh Lean 4.36.0 kernel check](lean/docs/1.md#reproduce-the-checks). The independent checker nanoda accepted all 51,046 declarations in the proof export, including dependencies. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`.

### Paper 2

**Submodular joint replenishment and facility location on lines and trees**

[PDF](preprints/02-ordered-assignment/ordered-submodular-assignment.pdf) · [LaTeX](preprints/02-ordered-assignment/build/ordered-submodular-assignment.tex) · [Sections](preprints/02-ordered-assignment/README.md) · [Lean](lean/docs/2.md) · [Python](preprints/02-ordered-assignment/code/README.md) · [Back to list](#papers)

**Abstract.** Each request has an interval of feasible dates. A single monotone submodular function prices each order by the requests it serves. With $N$ the smaller of the request and date counts, both the configuration LP gap and the best approximation factor attainable with polynomially many value queries are $\Theta(1+\log\log\log N)$. The rounding algorithm replaces the calendar by tree depths twice. Matching rates hold for facility location on a line or a weighted tree.

**Formalization.** [Partial Lean proof](lean/docs/2.md). Lean proves simultaneous rounding for rational interval plans and fees, a coverage LP gap, and a matroid-rank lower bound for algorithms with finite uniform randomness. LP optimization, running time and the holding-cost and facility-location extensions remain in the manuscript. Python implements the rounding procedure and checks numerical inequalities.

### Paper 3

**Explicit costs and sparse coverage in submodular assignment**

[PDF](preprints/03-explicit-assignment/explicit-submodular-assignment.pdf) · [LaTeX](preprints/03-explicit-assignment/build/explicit-submodular-assignment.tex) · [Sections](preprints/03-explicit-assignment/README.md) · [Back to list](#papers)

**Abstract.** The triple-logarithmic hardness of joint replenishment persists when the input describes the fee explicitly by coverage sets, a bipartite matching graph or a binary matrix. For any fixed $0<c<(\ln 2)/2$, approximation within $c\log_2\log_2\log_2 S$ is NP-hard, where $S$ counts clients or input bits. The result holds for laminar windows and for facility location on lines and ultrametrics. When each coverage feature belongs to at most $d$ clients, deterministic rounding achieves $\ln d-\ln\ln d+\ln 2+o(1)$.

**Formalization.** No formal proof is included.

### Paper 4

**Integral recovery with submodular costs and a small LP gap**

[PDF](preprints/04-rank-cost-recovery/rank-cost-recovery.pdf) · [LaTeX](preprints/04-rank-cost-recovery/build/rank-cost-recovery.tex) · [Sections](preprints/04-rank-cost-recovery/README.md) · [Companion to 5](#paper-5) · [Back to list](#papers)

**Abstract.** A relaxation may determine the cost of an optimum without revealing how to find one. For integer submodular costs, the paper bounds the number of value queries needed for exact recovery in terms of the additive LP gap. For matroid-rank costs, a vanishing relative loss is attainable with polynomially many queries precisely when the promised relative gap is $o(\ln n/n)$, both for spanning trees in graphs with $n$ edges and for three-date replenishment with $n$ requests.

**Formalization.** No formal proof is included.

### Paper 5

**Estimating nonnegative submodular functions everywhere**

[PDF](preprints/05-nonnegative-estimates/nonnegative-submodular-estimates.pdf) · [LaTeX](preprints/05-nonnegative-estimates/build/nonnegative-submodular-estimates.tex) · [Sections](preprints/05-nonnegative-estimates/README.md) · [Back to list](#papers)

**Abstract.** An estimate of a nonnegative submodular function must remain accurate even on sets chosen after the estimate is known. With polynomially many value queries, the optimal worst-case multiplicative distortion is $\Theta(n)$, even if the empty and full sets both have value zero. The proof uses two principal partitions for the upper bound and hides a pair of low-value sets for the lower bound. The same problem arises when subtracting LP dual prices from monotone ordering costs.

**Formalization.** No formal proof is included.

### Paper 6

**Optimal pointwise sketches for monotone submodular functions**

[PDF](preprints/06-monotone-sketches/monotone-submodular-sketches.pdf) · [LaTeX](preprints/06-monotone-sketches/build/monotone-submodular-sketches.tex) · [Sections](preprints/06-monotone-sketches/README.md) · [Lean](lean/docs/6.md) · [Python](preprints/06-monotone-sketches/code/README.md) · [Back to list](#papers)

**Abstract.** For a normalized monotone submodular function on $n$ elements, the maximum of a collection of additive prices can approximate all subsets simultaneously. A randomized polynomial-time construction for rational inputs of polynomial bit length attains the optimal distortion $O(\sqrt{n/\ln(en)})$. With polynomially many queries, attaining this order takes $\log^* n+O(1)$ adaptive batches in general. One batch suffices for matroid ranks.

**Formalization.** [Partial Lean proof](lean/docs/6.md). Lean proves existence of a finite sketch for rational fees and an adaptive query lower bound for learners with finite uniform randomness. The efficient randomized construction and the sharp batch bound remain in the manuscript. Python tests two implementations of the price construction.

### Paper 7

**Vertex cover recovery from exponentially accurate relaxations**

[PDF](preprints/07-vertex-cover-hierarchies/vertex-cover-hierarchies.pdf) · [LaTeX](preprints/07-vertex-cover-hierarchies/build/vertex-cover-hierarchies.tex) · [Sections](preprints/07-vertex-cover-hierarchies/README.md) · [Back to list](#papers)

**Abstract.** Suppose a vertex cover relaxation has unique optimal vertex coordinates and its value differs from the minimum by only $2^{-\Theta(n)}$. Even given the minimum size and those exact coordinates, finding a cover within a fixed factor of optimal can be NP-hard on connected, unweighted graphs of bounded degree. The constructions cover fixed positive rounds of several linear hierarchies and semidefinite Lovász–Schrijver, as well as fixed graph Lasserre orders of at least two.

**Formalization.** No formal proof is included.

### Paper 8

**Precision and recovery for set cover and set packing**

[PDF](preprints/08-cover-or-pack/cover-or-pack.pdf) · [LaTeX](preprints/08-cover-or-pack/build/cover-or-pack.tex) · [Sections](preprints/08-cover-or-pack/README.md) · [Lean](lean/docs/8.md) · [Back to list](#papers)

**Abstract.** In an unweighted set system on $m$ elements, assume the covering and packing LPs have equal value and both integer optimum sizes are known. A solver may return either an $\alpha\ln m$-approximate cover or an $m^\beta$-approximate packing. For fixed positive rational parameters and sufficiently large $m$, a polynomial-time algorithm exists when $\beta\ge 1/2$ or $\alpha+\beta\ge 1$. Elsewhere the task is NP-hard, even on square instances with common, unique, strictly fractional primal and dual optima.

**Formalization.** [Partial Lean proof](lean/docs/8.md). Given a sign matrix with an entrywise nonnegative inverse and the stated size and sum conditions, Lean verifies separate cover and packing instances with integer optimum two, exact LP values and unique fractional primal optima. The approximation tradeoff and reductions remain in the manuscript.

### Paper 9

**How close can a fractional coloring come to the chromatic number?**

[PDF](preprints/09-fractional-coloring/fractional-coloring.pdf) · [LaTeX](preprints/09-fractional-coloring/build/fractional-coloring.tex) · [Sections](preprints/09-fractional-coloring/README.md) · [Python](preprints/09-fractional-coloring/code/README.md) · [Back to list](#papers)

**Abstract.** For graphs on $n$ vertices, two extremal quantities have binary logarithm $\tfrac12 n\log_2 n-n+O(n/\log_2 n)$. They are the largest denominator of the fractional chromatic number and the largest minimum fold needed to attain it. The latter can be large even with fractional chromatic number eight and chromatic number nine. For graphs of chromatic number five, the reciprocal of the smallest positive gap below five has the same logarithmic asymptotics.

**Formalization.** No formal proof is included. Python checks the encoding and cycle loads in the eight-color examples.

### Paper 10

**Recovery above the basic LP for valued constraint satisfaction**

[PDF](preprints/10-valued-constraints/basic-lp-valued-constraints.pdf) · [LaTeX](preprints/10-valued-constraints/build/basic-lp-valued-constraints.tex) · [Sections](preprints/10-valued-constraints/README.md) · [Python](preprints/10-valued-constraints/code/README.md) · [Back to list](#papers)

**Abstract.** For fixed finite languages of integer cost tables with arbitrary nonnegative integer unary costs, a test for a common majority operation classifies the complexity of recovery above the basic LP. If one conservative majority preserves each table’s minimizers under all unary prices, an algorithm finds an optimal labeling in time $4^{P-L}$ times a polynomial in the input length, where $P$ is the optimum and $L$ the LP bound. Otherwise, fixed-factor approximation can be NP-hard even at $P=L$ with optimal primal and dual solutions supplied.

**Formalization.** No formal proof is included. Python verifies finite primal and dual certificates using rational arithmetic.

### Paper 11

**Denominators of fractional covering numbers**

[PDF](preprints/11-fractional-covers/fractional-cover-denominators.pdf) · [LaTeX](preprints/11-fractional-covers/build/fractional-cover-denominators.tex) · [Sections](preprints/11-fractional-covers/README.md) · [Lean](lean/docs/11.md) · [Python](preprints/11-fractional-covers/code/README.md) · [Back to list](#papers)

**Abstract.** Let $d_r(n)$ be the largest reduced denominator of the fractional vertex cover number of an $r$-uniform hypergraph with at most $n$ edges. For every fixed $r\ge 3$, the sequence $d_r(n)^{1/n}$ converges. For triples, the limit is at least the positive root of $x^3=x^2+1$ and below $1.554674$, ruling out the proposed value $\sqrt{2}$. The proof couples copies of a linear system in a cycle and controls cancellation in their objective values.

**Formalization.** [Partial Lean proof](lean/docs/11.md). Lean verifies the triple construction for every $n\ge 14$, uniqueness of both fractional optima and a denominator exceeding $2^{n/2}$ for $n\ge 100$. Convergence, the general upper bound and higher uniformities remain in the manuscript. Python constructs the fractional optima and checks the denominator recurrence.

### Paper 12

**Prescribed denominators and universal faces of the metric polytope**

[PDF](preprints/12-metric-polytope/metric-polytope.pdf) · [LaTeX](preprints/12-metric-polytope/build/metric-polytope.tex) · [Sections](preprints/12-metric-polytope/README.md) · [Back to list](#papers)

**Abstract.** Every integer $D\ge 3$ occurs as the least common denominator of a metric-polytope vertex on $O(\sqrt{\log D})$ nodes, with a specified distance equal to $1/D$. This order matches the determinant lower bound. The construction implements $m^2$ successive doublings on $O(m)$ nodes and yields a positive Max-Cut LP gap of $2^{-\Theta(n^2)}$ on simple unweighted tripartite graphs with $n$ vertices. A separate construction realizes every nonempty rational polytope as a face of a metric polytope up to affine isomorphism.

**Formalization.** No formal proof is included.

### Paper 13

**Determinants of sparse binary matrices**

[PDF](preprints/13-sparse-determinants/sparse-binary-determinants.pdf) · [LaTeX](preprints/13-sparse-determinants/build/sparse-binary-determinants.tex) · [Sections](preprints/13-sparse-determinants/README.md) · [Lean](lean/docs/13.md) · [Python](preprints/13-sparse-determinants/code/README.md) · [Back to list](#papers)

**Abstract.** How large can the determinant of a square binary matrix be if only the total number of ones is fixed? Interpolating the logarithmic bounds from consecutive projective-plane densities gives an upper bound with equality only for direct sums of the corresponding incidence blocks. At fixed density, a determinant within a constant factor of the interpolated bound permits only a bounded number of rows outside those blocks. When both planes exist, this stability yields exact eventual recurrences.

**Formalization.** [Partial Lean proof](lean/docs/13.md). Lean proves the tangent inequality and its equality cases for real $r\ge 3$, plus a penalty for irregular degrees at integer $r\ge 3$. The interpolation, full stability result and recurrences remain in the manuscript. Python checks the finite interpolation tables by rational interval arithmetic.

### Paper 14

**Set cover with prescribed set size and frequency**

[PDF](preprints/14-set-cover/set-cover-size-and-frequency.pdf) · [LaTeX](preprints/14-set-cover/build/set-cover-size-and-frequency.tex) · [Sections](preprints/14-set-cover/README.md) · [Back to list](#papers)

**Abstract.** Suppose each set contains at most $\Delta$ elements and each element belongs to at most $K$ sets. The leading hardness threshold for set cover is $K(1-\Delta^{-1/K})$, matching the leading term of the LP rounding bound as both parameters grow. The reduction is deterministic for each sufficiently large fixed pair of bounds. Its unit-cost instances attain both bounds at every set and element and have no repeated incidence rows or columns.

**Formalization.** No formal proof is included.

### Paper 15

**Two-to-one games with a polynomial alphabet**

[PDF](preprints/15-two-to-one-games/polynomial-alphabet-two-to-one-games.pdf) · [LaTeX](preprints/15-two-to-one-games/build/polynomial-alphabet-two-to-one-games.tex) · [Sections](preprints/15-two-to-one-games/README.md) · [Python](preprints/15-two-to-one-games/code/README.md) · [Back to list](#papers)

**Abstract.** For every sufficiently small fixed $t>0$, it is NP-hard to distinguish two-to-one games of value at least $1-t$ from games of value at most $t$ when the larger alphabet has size $O(t^{-12})$. The completeness error can be made arbitrarily small at the same alphabet size. The games are simple, unweighted and bipartite. The proof turns agreement between a point and an affine line into a correlation that permits Fourier decoding.

**Formalization.** No formal proof is included. Python checks the affine test, conditioning and decoding identities on finite examples.

### Paper 16

**Support degree, faces and tour recovery in the Held–Karp relaxation**

[PDF](preprints/16-held-karp/subtour-polytope.pdf) · [LaTeX](preprints/16-held-karp/build/subtour-polytope.tex) · [Sections](preprints/16-held-karp/README.md) · [Python](preprints/16-held-karp/code/README.md) · [Back to list](#papers)

**Abstract.** At a vertex of the symmetric subtour polytope on $n\ge 6$ cities, the maximum possible number of positive edges incident to one city is $\lceil n/2\rceil$. For distances one and two, a tour can be recovered optimally in polynomial time when the LP gap is below $1/2$ and the optimal face has dimension at most two. In dimension three, even fixed-factor approximation can be NP-hard with an exponentially small positive gap and all four optimal vertices supplied.

**Formalization.** No formal proof is included. Python checks support ranks, tours and optimal faces on explicit instances.

### Paper 17

**Recovering a vertex cover from the Lovász theta bound**

[PDF](preprints/17-theta/vertex-cover-theta.pdf) · [LaTeX](preprints/17-theta/build/vertex-cover-theta.tex) · [Sections](preprints/17-theta/README.md) · [Python](preprints/17-theta/code/README.md) · [Companion to 7](#paper-7) · [Back to list](#papers)

**Abstract.** When the Lovász theta bound is exact, unique optimal vertex coordinates determine a minimum vertex cover. A positive error as small as $2^{-2^{\Theta(n)}}$ can already make fixed-factor approximation NP-hard on connected graphs of bounded degree. The construction repeatedly pairs opposite perturbations to cancel their linear terms. At doubly exponential precision the exact data are supplied by arithmetic circuits. For errors of order $2^{-\Theta(n^d)}$ with fixed positive integer $d$, polynomially many bits suffice.

**Formalization.** No formal proof is included. Python checks the identities behind the paired perturbations.

### Paper 18

**A graph sketch for symmetric submodular functions**

[PDF](preprints/18-symmetric-sketches/symmetric-submodular-sketches.pdf) · [LaTeX](preprints/18-symmetric-sketches/build/symmetric-submodular-sketches.tex) · [Sections](preprints/18-symmetric-sketches/README.md) · [Python](preprints/18-symmetric-sketches/code/README.md) · [Back to list](#papers)

**Abstract.** A deterministic polynomial-time algorithm converts a value oracle for a normalized symmetric submodular function into a weighted graph on the same ground set. The square root of each cut weight underestimates the corresponding function value within a factor of $O(\sqrt n\log^9(2n))$. The square root of the graph energy gives the same guarantee for the entire Lovász extension. The construction allows arbitrary positive values and arbitrary families of zero cuts.

**Formalization.** No formal proof is included. Python checks the matrix averaging and scale selection steps on small rational examples.

### Paper 19

**Decompositions at low threshold rank and faster approximation of games**

[PDF](preprints/19-threshold-rank/threshold-rank-and-games.pdf) · [LaTeX](preprints/19-threshold-rank/build/threshold-rank-and-games.tex) · [Sections](preprints/19-threshold-rank/README.md) · [Python](preprints/19-threshold-rank/code/README.md) · [Back to list](#papers)

**Abstract.** How much edge weight can a graph retain if the normalized adjacency matrix of each remaining component has at most $n^\beta$ eigenvalues above $\lambda$? For $0<\lambda\le 0.9$ and sufficiently small $\beta>0$ with $n^\beta\ge2$, the paper determines the worst-case fraction up to constants in the exponent. The guarantee applies to weighted graphs, and simple unweighted graphs witness the obstruction. For a Unique Game with $k$ labels and optimum error $\varepsilon$, the algorithm achieves error $O(\sqrt{\varepsilon})$ for fixed $\beta$, in time $k^{O(n^\beta)}$ times a polynomial.

**Formalization.** No formal proof is included. Python checks the decomposition procedure on a finite graph family.

### Paper 20

**Optimal oracle approximation for fixed menus**

[PDF](preprints/20-fixed-menus/fixed-menu-assignment.pdf) · [LaTeX](preprints/20-fixed-menus/build/fixed-menu-assignment.tex) · [Sections](preprints/20-fixed-menus/README.md) · [Python](preprints/20-fixed-menus/code/README.md) · [Back to list](#papers)

**Abstract.** Each client chooses a destination from a prescribed menu, and a common monotone submodular function prices each destination’s assigned clients. For any fixed finite family of menus, a computable supremum over finite type systems with admissible refinements determines the optimal polynomial-query approximation threshold, with or without additive assignment costs. Polynomial-time algorithms approach it to any fixed additive tolerance. Every strictly better ratio requires exponentially many queries, even for matroid ranks with optimal primal and dual LP solutions supplied.

**Formalization.** No formal proof is included. Python checks two finite examples against the tables in the manuscript.

### Paper 21

**Deterministic hardness for submodular allocation and facility location**

[PDF](preprints/21-deterministic-transfer/deterministic-submodular-hardness.pdf) · [LaTeX](preprints/21-deterministic-transfer/build/deterministic-submodular-hardness.tex) · [Sections](preprints/21-deterministic-transfer/README.md) · [Python](preprints/21-deterministic-transfer/code/README.md) · [Companion to 22](#paper-22) · [Back to list](#papers)

**Abstract.** A deterministic reduction converts finite submodular assignment gaps into computational hardness while preserving the fractional optimum and its primal and dual certificates. For metric facility location with one common matroid rank given by an evaluation circuit, it yields an $\Omega(\log\log N)$ approximation gap in the number of clients $N$, matching the known order of approximation. The proof uses an entropy inequality to limit how many candidate witnesses are needed to evaluate any one order.

**Formalization.** No formal proof is included. Python checks the numerical certificates for the examples with several axes and the Vámos matroid.

### Paper 22

**Monotone submodular multiway partition**

[PDF](preprints/22-multiway-partition/monotone-multiway-partition.pdf) · [LaTeX](preprints/22-multiway-partition/build/monotone-multiway-partition.tex) · [Sections](preprints/22-multiway-partition/README.md) · [Python](preprints/22-multiway-partition/code/README.md) · [Back to list](#papers)

**Abstract.** Partition a ground set into parts containing one prescribed terminal each, minimizing the sum of a common monotone submodular function over the parts. A deterministic algorithm achieves an approximation factor of $1.29989$. For any supplied feasible fractional assignment, rounding with shared random bits gives an expected cost at most $1.29989$ times its Lovász price without querying the fee. A lower bound of $1.2131$ holds for polynomial-query algorithms and, assuming $\mathrm{P}\ne\mathrm{NP}$, for polynomial-time algorithms with evaluation circuits.

**Formalization.** No formal proof is included. Python checks the rounding inequalities and the lower-bound instance mixing pairs and triples.

### Paper 23

**Explicit costs in submodular facility location**

[PDF](preprints/23-facility-location/explicit-facility-location.pdf) · [LaTeX](preprints/23-facility-location/build/explicit-facility-location.tex) · [Sections](preprints/23-facility-location/README.md) · [Back to list](#papers)

**Abstract.** The leading approximation threshold is $\ln\ln S$ for metric facility location with a common explicit unit-coverage fee and for universal stochastic facility location with unit opening prices and uniformly distributed distinct scenarios. Here $S$ may count clients, facilities or input bits. Rounding achieves $\ln\ln S+O(\ln\ln\ln S)$, while approximation within $\ln\ln S-(\ln\ln S)^\varepsilon$ is NP-hard for every fixed $0<\varepsilon<1$. The hardness extends to explicit transversal, binary and rational matroid ranks.

**Formalization.** No formal proof is included.

### Paper 24

**Exact submodular minimization with small integer values**

[PDF](preprints/24-bounded-integer-sfm/bounded-value-submodular-minimization.pdf) · [LaTeX](preprints/24-bounded-integer-sfm/build/bounded-value-submodular-minimization.tex) · [Sections](preprints/24-bounded-integer-sfm/README.md) · [Python](preprints/24-bounded-integer-sfm/code/README.md) · [Back to list](#papers)

**Abstract.** For each fixed $0<\varepsilon<1$, exact minimization of an integer submodular function with values in $[0,n\exp((\ln n)^\varepsilon)]$ requires $\Omega_\varepsilon(n\log\log n)$ expected value queries in the worst case. This holds for bounded-error randomized algorithms even when testing a specified set under a uniqueness promise. Every range $[0,nB]$ with $B$ tending to infinity forces superlinear complexity. The construction combines independent instances of Fox’s layered family so each query inspects at most one.

**Formalization.** No formal proof is included. Python checks the selector construction on finite trees, subsets and elementary squares.
