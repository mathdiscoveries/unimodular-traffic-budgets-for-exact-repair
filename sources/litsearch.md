# Search log

> This package omits the external script described here.

Claim: Total unimodularity decides when single-parity layers attain every repair-traffic tradeoff
Pod: arxiv-1901-00911-cascade-cod-deepen-6a9e18cebad2; role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T11:45:57Z | arxiv |  |  | all:"exact repair" AND all:"heterogeneous" AND all:"regenerating codes" | 0 | 0 | records/20261223T114557Z-arxiv-all-exact-repair-and-all-heterogeneous-a.json |
| 2026-12-23T11:46:06Z | hexagon |  |  | exact repair regenerating codes total unimodularity traffic | 0 | 0 | records/20261223T114606Z-hexagon-exact-repair-regenerating-codes-total-un.json |
| 2026-12-23T11:46:11Z | datacite |  |  | Tian AND (conjecture OR regenerating codes) | 823 | 10 | records/20261223T114611Z-datacite-tian-and-conjecture-or-regenerating-code.json |
| 2026-12-23T11:46:46Z | oeis |  |  | regenerating codes | 1 | 1 | records/20261223T114646Z-oeis-regenerating-codes.json |
| 2026-12-23T11:46:56Z | scholar | arxiv-1901-00911-cascade-cod-deepen-6a9e18cebad2 | novelty | totally unimodular matrices simultaneous rounding integer decomposition property |  | 10 | records/20261223T114655Z-scholar-totally-unimodular-matrices-simultaneous.json |
| 2026-12-23T11:47:03Z | core | arxiv-1901-00911-cascade-cod-deepen-6a9e18cebad2 | novelty | entropy inequalities exact repair asymmetric node capacities subset bounds | 4775859 | 10 | records/20261223T114703Z-core-entropy-inequalities-exact-repair-asymme.json |
| 2026-12-23T11:47:23Z | arxiv |  |  | all:"(4,3,3)" AND all:"exact-repair" | 4 | 4 | records/20261223T114723Z-arxiv-all-4-3-3-and-all-exact-repair.json |
| 2026-12-23T11:47:29Z | arxiv |  |  | all:"(5,4,4)" AND all:"exact-repair" | 1 | 1 | records/20261223T114729Z-arxiv-all-5-4-4-and-all-exact-repair.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2611.40189 | Exact Storage–Repair-Bandwidth Tradeoff for (n,k,d=k) Exact-Repair Regenerating Codes | relative | Theorem 1. “storage α, and per-helper bandwidth β” with M≤(n−1)α and choose(r+1,2)M≤n choose(r,2)α+choose(n,2)β. Tian settles common caps, including nonlinear codes. Averaging can recover the global tradeoff but loses independent overlapping group constraints and gives no non-TU exclusion. |
| C2 | arxiv | arXiv:1901.00911 | Cascade Codes for Distributed Storage Systems | relative | Theorem 1, (3). “can be achieved by the cascade codes proposed in this paper” for modes 1 through k. Elyasi and Mohajer give common-parameter achievable triples for k≤d<n. Setting k=d=n−1 gives operating points without a converse for group budgets. |
| C3 | arxiv | arXiv:1211.0415 | Capacity and Security of Heterogeneous Distributed Storage Systems | relative | Theorem 1 and Section II. “We focus on functional repair” and “node average capacity” and “average repair bandwidth”. Ernvall et al. bound heterogeneous functional repair by averages. Requiring identical replacement contents and retaining every induced traffic sum changes both the feasible codes and the projection. |
| C4 | arxiv | arXiv:2611.17765 | Jing, Guo, Xie, Yuan, Toward the Minimal Set of Information Inequalities in Regenerating Codes: An Algebraic Approach, 2026, arXiv:2611.17765 | relative | Theorem III.3. “Irredundancy of System 3” for every n≥2 in closed-set entropy coordinates. Jing et al. reduce Shannon constraints under the same repair dependencies. Facets of that outer system do not identify its achievable projection or classify group families. |
| C5 | arxiv | arXiv:1501.03983 | N. Prakash, M. Nikhil Krishnan, The Storage-Repair-Bandwidth Trade-off of Exact Repair Linear Regenerating Codes for the Case d = k = n-1, IEEE ISIT 2015 | relative | Theorem 1.1. “Consider an exact repair linear regenerating code” with common (α,β), n≥4. Prakash and Krishnan bound linear codes with uniform parameters, leaving heterogeneous traffic and the arbitrary nonlinear converse open. |
| C6 | arxiv | arXiv:1408.0377 | C. Tian, B. Sasidharan, V. Aggarwal, V. A. Vaishampayan, P. V. Kumar, Layered Exact-Repair Regenerating Codes via Embedded Error Correction and Block Designs, IEEE Transactions on Information Theory, 2015 | relative | Canonical Codes Using Restricted Steiner Systems and BIBDs, encoding step 2. “Since each component code ci has one parity symbol, it can withstand up to one erasure” on each design block. Tian et al. already use the parity layer for d=k=n−1. The audited contribution concerns simultaneous selection for TU rows and necessity against all codes, beyond the known building block. |
| C7 | arxiv | arXiv:1710.02821 | J. Sohn, B. Choi, S. W. Yoon, J. Moon, Capacity of Clustered Distributed Storage, IEEE Transactions on Information Theory, 2019 | relative | Theorem 1. “system with parameters (n, k, L, α, βI , βc)” uses two helper rates in a sum of minima. Sohn et al. fix clusters and intra/inter helper rates. Aggregate caps on induced pairs allow different allocations even for a partition and extend to intersecting sets. |
| C8 | arxiv | arXiv:1802.04031 | H. Hou, P. P. C. Lee, K. W. Shum, Y. Hu, Rack-Aware Regenerating Codes for Data Centers, IEEE Transactions on Information Theory, 2019 | relative | Theorem 2 and abstract. “optimal trade-off curve under functional repair” for cross-rack bandwidth, with exact constructions at extrema. Hou et al. optimize cross-rack downloads with rack helpers. This differs from directed node repair summed inside each group and gives no universal exact-repair criterion. |
| C9 | arxiv | arXiv:1312.0914 | Characterizing the Rate Region of the (4,3,3) Exact-Repair Regenerating Codes | relative | Theorem 1. Normalized inequalities 3α≥1, 2α+β≥1, 4α+6β≥3, 6β≥1. |
| C10 | arxiv | arXiv:1503.00011 | A Note on the Rate Region of Exact-Repair Regenerating Codes | relative | Theorem 1. Normalized inequalities 4α≥1, 3α+β≥1, 15α+10β≥6, 5α+10β≥3, 10β≥1. |
| C11 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/dorn-1410.5186-sm-cdist/TARGET.md | dorn 1410.5186 sm cdist | irrelevant | TARGET.md lines 169–175. “Complexity of Unweighted (SM, A, C_dist)-Bribery” concerns voting with CP-nets, unrelated to storage or incidence decomposition. |
| C12 | arxiv | arXiv:1305.2440 | Rate Region of the (4,3,3) Exact-Repair Regenerating Codes | relative | Theorem 1. “The rate region R of the (n, k, d) = (4, 3, 3)” concerns the same common-rate case as C9. |
| C13 | arxiv | arXiv:1406.4852 | Outer bounds for exact repair codes | relative | Theorem 3.2. “let q, r, s be positive integers with q + r + s ≤ k” and auxiliary sets with empty intersection give scalar file bounds, not row budgets. |
| C14 | arxiv | arXiv:1312.6079 | An Improved Outer Bound on the Storage-Repair-Bandwidth Tradeoff of Exact-Repair Regenerating Codes | relative | Corollary 4.2. “optimal tradeoff between α and dβ” separates exact from functional repair in specified ranges, without a group classification. |
| C15 | arxiv | arXiv:2610.28199 | Exact Storage-Repair-Bandwidth Tradeoffs for (6,5,5) and (7,6,6) Exact-Repair Regenerating Codes | relative | Theorem 1. “For (6, 5, 5) and (7, 6, 6) exact-repair regenerating codes” gives two more symmetric regions only. |
| C16 | scholar | https://link.springer.com/chapter/10.1007/978-3-642-95322-4_2 | Baum and Trotter, Integer Rounding and Polyhedral Decomposition for Totally Unimodular Systems | relative | Original abstract. “every integral vector of P(kb) is the sum of k integral vectors of P(b)” for all integral right sides under TU. Applies to stacked signed rows and box bounds. Failure for some right side does not exclude nonlinear codes. |
| C17 | web | https://scispace.com/pdf/integer-decomposition-for-polyhedra-defined-by-nearly-1240uh6f6h.pdf | Integer decomposition for polyhedra defined by nearly totally unimodular matrices | relative | Theorem 1. “PA,b has the integer decomposition property” for an integer hull. Membership in a scaled hull is stronger than satisfying the raw relaxation. |
| C18 | oeis | https://oeis.org/A222136 | A222136 | irrelevant | OEIS search record. “Number of Fractional Repetition codes for n nodes.” Enumeration alone gives no rate region. |

## Unavailable

## Not searched

- Unindexed seminar notes, print-only monographs and results beyond returned search pages were not examined. C16 uses the original Springer abstract only.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

For every n≥2 and set system containing the ground set, every alphabet size q≥2 and nonnegative real caps and rate, put x=a/R for R>0, 0≤a≤α, x in the unit cube, F=R(sum x−1), and B≥Rφ(Ax) coordinatewise for incidence A and linearly interpolated choose-two φ. R=0 permits only zero rate and a=0.
 
A. Integer programming. TU is asserted equivalent to universal exactness of this relaxation for the coding region below. For integral a,R,F under TU, decompose a into R nonzero binary columns with summed within-row pair counts ≤B, realizing parity layers. Rational feasible data allow common scaling. Simultaneous floor/ceiling rounding and integer decomposition are search leads for this construction alone.
 
B. Entropy region. Project the closure of uniform finite file models with deterministic node variables and outgoing edge variables determined by their tails, any n−1 nodes determining the file and incoming edges determining their head. Bound log-q word capacities per node and half the sum of directed capacities induced by each row, divide all by common N, and lower bound normalized file entropy by F. Equality with the above projection for all budgets characterizes TU. Failure requires rational feasible positive rate excluded for every alphabet even in closure. Entropy cone inequalities are a search lead, without assuming entropies equal lengths.

A. Scholar — totally unimodular matrices simultaneous rounding integer decomposition property — 10 returned. C16 applies with rows A, −A and identity, bounds ceil(Ax), −floor(Ax) and ones. The V row excludes empty layers when R>0. C17 concerns the integer hull. Neither comparison transfers an integer obstruction to all entropic codes.

B. CORE — entropy inequalities exact repair asymmetric node capacities subset bounds — 10 returned, generic entropy results. Web follow-up — "exact-repair" regenerating codes heterogeneous subset bandwidth Tian tradeoff 2026 — C15 covers symmetric cases. Web — "exact repair" "total unimodularity" regenerating codes asymmetric subgroup traffic — unrelated majority-rule repair surfaced. Web — "integer decomposition" totally unimodular Baum Trotter theorem polyhedra — C17. Springer search — "Integer rounding and polyhedral decomposition" Baum Trotter abstract Springer — C16.

## Special cases

Compare C1, C9–C10 and C12 with ℒ={V}, all storage caps α and B_V=choose(n,2)β. Concatenating permutations makes each directed length the original ordered sum divided by n(n−1) after normalization. Common helper caps conversely imply this total. Put s=sum a. Substituting R=s−F gives choose(r+1,2)F≤choose(r,2)s+B_V. Taking s=nα and all a=α weakens every such bound and is feasible exactly when F≤(n−1)α and those bounds hold. The r=n row follows from r=n−1 and the storage bound. Thus r=1 through n−1 give precisely the rows below including equality. Normalize α,β by positive F. Zero rate uses the empty code, and zero storage or traffic forces zero rate. The symmetric comparisons concern normalized regions, not alphabet-specific one-block claims.

For (4,3,3), Chao Tian’s Theorem 1 in arXiv:1312.0914 agrees for equal storage caps and the sole group V, since B_V=6β and division by F>0 give exactly 3α≥1, 2α+β≥1, 4α+6β≥3, 6β≥1.

For (5,4,4), Chao Tian’s Theorem 1 in arXiv:1503.00011 agrees for equal storage caps and the sole group V, since B_V=10β and division by F>0 give exactly 4α≥1, 3α+β≥1, 15α+10β≥6, 5α+10β≥3, 10β≥1.
