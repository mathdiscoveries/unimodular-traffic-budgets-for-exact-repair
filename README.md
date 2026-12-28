# Total unimodularity characterizes exactness of the linear relaxation for group repair traffic (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A file is stored on `n ≥ 2` nodes so that any `n − 1` of them determine it. When a node fails, each
other node sends it a message computed from its own word, and these messages determine the lost word
exactly. Node `i` has a storage budget `α_i`. A family `L` of node groups is given, and each group `T`
in `L` has a budget `B_T` for its internal traffic, which is half the total length of the messages
between ordered pairs of distinct nodes in `T`. The group of all nodes belongs to `L`. The file size
must reach a rate `F`. Budgets are achievable if codes meet them up to any `ε > 0` after division by a
common block length.

The *conditions* ask for real numbers `a_i` and `R` with

- `0 ≤ a_i ≤ α_i` and `a_i ≤ R` for every node `i`, and `F = ∑ a_i − R`;
- `B_T ≥ r ∑_{i ∈ T} a_i − r(r+1)R/2` for every `T` in `L` and every integer `1 ≤ r ≤ |T|`.

**Main theorem.** The conditions describe the achievable budgets, for every alphabet size `q ≥ 2` and
all nonnegative real budgets, if and only if the incidence matrix of `L` is totally unimodular.

If the matrix is totally unimodular, superpositions of single-parity layers realize all nonnegative
integral data that satisfy the conditions. If it is not, the conditions are still necessary, but some
nonnegative rational budgets satisfy them and are not achievable. The obstruction separates the
linear relaxation from the achievable region. Whether parity layers exhaust the achievable region in
that case remains open here.
The original search heading in `sources/litsearch.md` is a historical description of the question.

## Scope

The package proves **7 of 7** theorems stated in `Challenge.lean`. None of them assumes an outside
result. The library has no `sorry` and no `native_decide`. The axioms are `propext`,
`Classical.choice` and `Quot.sound`.

The codes may use arbitrary functions, so nonlinear codes are included. Only the case where all
`n − 1` surviving nodes take part in recovery and repair is treated.

## Theorems

All names are in the namespace `UnimodularTrafficBudgetsForExactRepair`.

- `group_budget_iff_totallyUnimodular`. For n ≥ 2 and a family L of node sets that contains the full
  node set, the incidence matrix of L is totally unimodular if and only if the linear conditions
  describe the achievable budgets for all alphabet sizes q ≥ 2 and all nonnegative real
  budgets. The statement also contains the constructions for nonnegative integral and rational data
  that satisfy the conditions and the nonnegative rational budgets that fail when the matrix is not
  totally unimodular.
- `totallyUnimodular_iff_achievable_iff_conditions`. The equivalence alone: for n ≥ 2 and a family L
  that contains the full node set, total unimodularity holds if and only if, for every q ≥ 2 and all
  nonnegative real budgets, achievability is the same as the linear conditions.
- `integral_data_layers`. For n ≥ 2, q ≥ 2 and a family L that contains the full node set: if the
  matrix is totally unimodular and the budgets B_T are nonnegative, nonnegative integers a_i, R and
  F that satisfy the conditions are realized at block length 1 by a superposition of R single-parity
  layers, with file size F, storage a_i at node i and traffic at most B_T in each group T of L.
- `rational_data_layers`. For n ≥ 2, q ≥ 2 and a family L that contains the full node set: if the
  matrix is totally unimodular and nonnegative rational budgets satisfy the conditions, then for
  some N > 0 a superposition of single-parity layers has file size NF, storage at most Nα_i at node
  i and traffic at most N·B_T in each group T of L.
- `exists_rational_not_achievable`. For n ≥ 2 and a family L that contains the full node set: if the
  matrix is not totally unimodular, some nonnegative rational budgets with F > 0 satisfy the
  conditions but are not achievable for any q ≥ 2. Nonlinear codes and limits of codes are included.
- `conditions_of_achievable`. For n ≥ 2, q ≥ 2 and every family that contains the full node set,
  nonnegative achievable budgets satisfy the linear conditions. Total unimodularity is not assumed.
- `layerSuperposition_exists_and_measures`. For q ≥ 2, a superposition of single-parity layers on
  any list of nonempty sets exists as an exact-repair code, and the file size, storage and traffic
  of every such superposition are the sums over the layers.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements, their proofs and the
  comparison settings.
- `UnimodularTrafficBudgetsForExactRepair/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `UnimodularTrafficBudgetsForExactRepair/Entropy.lean` and `OrderedRepair.lean`: entropy of functions on a finite
  set, conditional copies, and the ordered repair inequality.
- `UnimodularTrafficBudgetsForExactRepair/Necessity.lean`: the inequality for each group of nodes, and the limit.
- `UnimodularTrafficBudgetsForExactRepair/Layers.lean`: single-parity layers and their superpositions.
- `UnimodularTrafficBudgetsForExactRepair/Rounding.lean` and `Sufficiency.lean`: integral rounding for totally
  unimodular matrices, and the constructions.
- `UnimodularTrafficBudgetsForExactRepair/Obstruction.lean`: the budgets that fail without total unimodularity.
- `UnimodularTrafficBudgetsForExactRepair/Main.lean`: the two equivalences.
- `UnimodularTrafficBudgetsForExactRepair/Sanity.lean`: witnesses for the hypotheses, and tests of each definition.
- `UnimodularTrafficBudgetsForExactRepair/Verify.lean`: the axioms of each theorem.
- `sources/`: the mathematics (`target.md`), its written proof (`proof.md`), where the Lean proof
  takes another route (`lean-proof.md`), and prior work (`litsearch.md`).

## Prior Work and Antecedents

The closest earlier result is Tian's exact tradeoff for equal storage and equal message lengths
(arXiv:2611.40189). The theorem here has a storage budget for each node and traffic budgets for a family
of groups that may overlap. The entropy inequality behind the necessity of the conditions is Tian's.

- Chao Tian, *Exact Storage–Repair-Bandwidth Tradeoff for (n,k,d=k) Exact-Repair Regenerating
  Codes*, [arXiv:2611.40189](https://arxiv.org/abs/2611.40189). Source of the ordered repair
  inequality and of its proof by conditional copies (Section 4), proved in OrderedRepair.lean. Its
  Theorem 1 gives the exact tradeoff for equal parameters.
- Mehran Elyasi and Soheil Mohajer, *Cascade Codes for Distributed Storage Systems*,
  [arXiv:1901.00911](https://arxiv.org/abs/1901.00911). Achievable operating points with equal
  parameters. There are no group budgets.
- Chao Tian, Birenjith Sasidharan, Vaneet Aggarwal, Vinay A. Vaishampayan and P. Vijay Kumar,
  *Layered Exact-Repair Regenerating Codes via Embedded Error Correction and Block Designs*,
  [arXiv:1408.0377](https://arxiv.org/abs/1408.0377). The single-parity layer and the superposition
  of layers are known from this work.
- Chao Tian, *Characterizing the Rate Region of the (4,3,3) Exact-Repair Regenerating Codes*,
  [arXiv:1312.0914](https://arxiv.org/abs/1312.0914). The case of four nodes with equal parameters.
- Chao Tian, *Rate Region of the (4,3,3) Exact-Repair Regenerating Codes*,
  [arXiv:1305.2440](https://arxiv.org/abs/1305.2440). The same case of four nodes with equal
  parameters.
- Chao Tian, *A Note on the Rate Region of Exact-Repair Regenerating Codes*,
  [arXiv:1503.00011](https://arxiv.org/abs/1503.00011). The case of five nodes with equal
  parameters.
- Chao Tian, *Exact Storage-Repair-Bandwidth Tradeoffs for (6,5,5) and (7,6,6) Exact-Repair
  Regenerating Codes*, [arXiv:2610.28199](https://arxiv.org/abs/2610.28199). The cases of six and
  seven nodes with equal parameters.
- N. Prakash and M. Nikhil Krishnan, *The Storage-Repair-Bandwidth Trade-off of Exact Repair Linear
  Regenerating Codes for the Case d = k = n-1*,
  [arXiv:1501.03983](https://arxiv.org/abs/1501.03983). Bounds for linear codes with equal
  parameters.
- Iwan M. Duursma, *Outer bounds for exact repair codes*,
  [arXiv:1406.4852](https://arxiv.org/abs/1406.4852). Bounds on the file size for equal parameters.
- Birenjith Sasidharan, Kaushik Senthoor and P. Vijay Kumar, *An Improved Outer Bound on the
  Storage-Repair-Bandwidth Tradeoff of Exact-Repair Regenerating Codes*,
  [arXiv:1312.6079](https://arxiv.org/abs/1312.6079). A bound that separates exact from functional
  repair for equal parameters.
- Rui-Juan Jing, Laigang Guo, Yan-Feng Xie and Chun-Ming Yuan, *Toward the Minimal Set of
  Information Inequalities in Regenerating Codes: An Algebraic Approach*,
  [arXiv:2611.17765](https://arxiv.org/abs/2611.17765). Irredundant Shannon inequalities under the
  same repair dependencies.
- Toni Ernvall, Salim El Rouayheb, Camilla Hollanti and H. Vincent Poor, *Capacity and Security of
  Heterogeneous Distributed Storage Systems*, [arXiv:1211.0415](https://arxiv.org/abs/1211.0415).
  Functional repair with unequal nodes, bounded by averages.
- Jy-yong Sohn, Beongjun Choi, Sung Whan Yoon and Jaekyun Moon, *Capacity of Clustered Distributed
  Storage*, [arXiv:1710.02821](https://arxiv.org/abs/1710.02821). Storage in clusters with two
  helper rates.
- Hanxu Hou, Patrick P. C. Lee, Kenneth W. Shum and Yuchong Hu, *Rack-Aware Regenerating Codes for
  Data Centers*, [arXiv:1802.04031](https://arxiv.org/abs/1802.04031). Traffic between racks under
  functional repair.
- S. Baum and L. E. Trotter, *Integer Rounding and Polyhedral Decomposition for Totally Unimodular
  Systems*, 1978, [doi:10.1007/978-3-642-95322-4_2](https://doi.org/10.1007/978-3-642-95322-4_2).
  Integral decomposition for totally unimodular systems. Only the abstract was read. Rounding.lean
  proves the decomposition used here directly.
- Dion Gijswijt, *Integer Decomposition for Polyhedra Defined by Nearly Totally Unimodular
  Matrices*, SIAM J. Discrete Math. (2005),
  [doi:10.1137/s089548010343569x](https://doi.org/10.1137/s089548010343569x). Integral decomposition
  for a larger class of matrices.
- A. J. Hoffman and J. B. Kruskal, *Integral Boundary Points of Convex Polyhedra*, 1956,
  [doi:10.1515/9781400881987-014](https://doi.org/10.1515/9781400881987-014). Source of the
  integrality principle for totally unimodular matrices. Not read. Rounding.lean proves the form
  used here directly.

- S. Mohajer, [Information-Theoretic Optimality of Cascade Codes for k = 4](https://arxiv.org/abs/2612.31956), 2026, Theorem 1. Common caps with four-node reconstruction and at least four helpers.
- A. J. Hoffman and J. B. Kruskal, [Integral Boundary Points of Convex Polyhedra](https://doi.org/10.1007/978-3-540-68279-0_3), reprint, 2009. The summary gives integrality for totally unimodular systems.

## Verification

```sh
lake build UnimodularTrafficBudgetsForExactRepair Solution
lake env lean UnimodularTrafficBudgetsForExactRepair/Verify.lean
```

Result page: https://mathdiscoveries.org/results/unimodular-traffic-budgets-for-exact-repair

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
