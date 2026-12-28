/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Group repair-traffic budgets and total unimodularity

Exact-repair storage codes on `n` nodes, where any `n - 1` nodes determine the file and a failed node is
repaired from messages of the other `n - 1` nodes. Each node has a storage budget, and each group of
nodes in a family `L` has a budget for the repair traffic inside the group. The family contains the
group of all nodes, `n ≥ 2`, and the budgets are nonnegative. This file states that a list of linear
inequalities describes the achievable budgets for every alphabet size `q ≥ 2` exactly when the
incidence matrix of `L` is totally unimodular, and that single-parity layers then attain all integral
and rational budgets that satisfy the inequalities.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

/-- An exact-repair code on the nodes `Fin n` over the alphabet `ZMod q`, with reconstruction degree
and repair degree `n - 1`. All maps are deterministic and otherwise arbitrary.

* `File` is the set of files. It is finite and nonempty.
* Node `i` stores the word `W i f` of `len i` symbols.
* When node `j` fails, node `i ≠ j` sends the message `S i j` of `msgLen i j` symbols, a function of
  the word stored at node `i`.
* `reconstruct`: the words of the nodes other than `i` determine the file.
* `repair`: the messages sent to node `j` determine the word of node `j`.

The values `S i i` and `msgLen i i` have no meaning and are never used. -/
structure ExactRepairCode (n q : ℕ) where
  /-- The set of files. -/
  File : Type
  /-- There are finitely many files. -/
  finite : Finite File
  /-- There is at least one file. -/
  nonempty : Nonempty File
  /-- The storage length of each node, in symbols. -/
  len : Fin n → ℕ
  /-- The length of the message from node `i` to node `j`, in symbols. -/
  msgLen : Fin n → Fin n → ℕ
  /-- The word stored at node `i`. -/
  W : (i : Fin n) → File → (Fin (len i) → ZMod q)
  /-- The message from node `i` when node `j` fails. -/
  S : (i j : Fin n) → (Fin (len i) → ZMod q) → (Fin (msgLen i j) → ZMod q)
  /-- The words of any `n - 1` nodes determine the file. -/
  reconstruct : ∀ i f g, (∀ j, j ≠ i → W j f = W j g) → f = g
  /-- The `n - 1` messages sent to node `j` determine its word. -/
  repair : ∀ j f g, (∀ i, i ≠ j → S i j (W i f) = S i j (W i g)) → W j f = W j g

/-- The file size `log_q |File|`. -/
noncomputable def ExactRepairCode.fileSize {n q : ℕ} (C : ExactRepairCode n q) : ℝ :=
  Real.logb q (Nat.card C.File)

/-- The internal traffic in the group `T`: half the sum of the message lengths over all ordered pairs
of distinct nodes of `T`. -/
noncomputable def ExactRepairCode.traffic {n q : ℕ} (C : ExactRepairCode n q)
    (T : Finset (Fin n)) : ℝ :=
  (∑ i ∈ T, ∑ j ∈ T, if i = j then (0 : ℝ) else (C.msgLen i j : ℝ)) / 2

/-- The budgets `α` (storage of each node), `B` (internal traffic of each group in `L`) and the file
rate `F` are `q`-achievable: for every `ε > 0` some block length `N ≥ 1` and some exact-repair code
meet them up to `ε`, after division by `N`. Only the values of `B` on `L` matter. -/
def Achievable {n : ℕ} (q : ℕ) (L : Finset (Finset (Fin n))) (α : Fin n → ℝ)
    (B : Finset (Fin n) → ℝ) (F : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∃ C : ExactRepairCode n q,
    (N : ℝ) * (F - ε) ≤ C.fileSize ∧ (∀ i, (C.len i : ℝ) ≤ N * (α i + ε)) ∧
    ∀ T ∈ L, C.traffic T ≤ N * (B T + ε)

/-- The traffic inequalities `B_T ≥ r ∑_{i ∈ T} a_i - r (r + 1) R / 2` for all `T` in `L` and all
integers `r` with `1 ≤ r ≤ |T|`. -/
def TrafficBound {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n) → ℝ)
    (a : Fin n → ℝ) (R : ℝ) : Prop :=
  ∀ T ∈ L, ∀ r : ℕ, 1 ≤ r → r ≤ T.card →
    (r : ℝ) * (∑ i ∈ T, a i) - (r : ℝ) * (r + 1) / 2 * R ≤ B T

/-- The linear conditions on the budgets: there are real numbers `a i` and `R` with
`0 ≤ a i ≤ α i`, `a i ≤ R`, `F = ∑ i, a i - R` and the traffic inequalities. -/
def Conditions {n : ℕ} (L : Finset (Finset (Fin n))) (α : Fin n → ℝ)
    (B : Finset (Fin n) → ℝ) (F : ℝ) : Prop :=
  ∃ (a : Fin n → ℝ) (R : ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ α i ∧ a i ≤ R) ∧
    F = (∑ i, a i) - R ∧ TrafficBound L B a R

/-- The incidence matrix of the family `L`: a row for each `T` in `L`, a column for each node, and the
entry `1` if the node is in `T` and `0` otherwise. -/
def incidence {n : ℕ} (L : Finset (Finset (Fin n))) : Matrix {T // T ∈ L} (Fin n) ℤ :=
  Matrix.of fun T i => if i ∈ T.1 then 1 else 0

/-- The files of the single-parity layer on `S`, written as the symbols stored at the nodes: the
symbol is `0` outside `S`, and the symbol at `p` is the sum of the symbols at the other nodes of `S`.
For `p ∈ S` the other `|S| - 1` symbols are free. -/
def LayerFile {n : ℕ} (q : ℕ) (S : Finset (Fin n)) (p : Fin n) : Type :=
  {v : Fin n → ZMod q // (∀ i, i ∉ S → v i = 0) ∧ v p = ∑ i ∈ S.erase p, v i}

/-- The code `C` is the superposition of independent single-parity layers on the sets
`S 0, …, S (m - 1)`. The node `p k ∈ S k` stores the sum in layer `k`. A file is a choice of one file
in each layer. The word of node `i` lists its symbols in the layers with `i ∈ S k`, and the message
from `i` to `j` lists the symbols of `i` in the layers with `i ∈ S k` and `j ∈ S k`, in some order. -/
def IsLayerSuperposition {n q m : ℕ} (C : ExactRepairCode n q)
    (S : Fin m → Finset (Fin n)) : Prop :=
  ∃ p : Fin m → Fin n, (∀ k, p k ∈ S k) ∧
  ∃ e : C.File ≃ ((k : Fin m) → LayerFile q (S k) (p k)),
    (∀ i, ∃ σ : Fin (C.len i) ≃ {k : Fin m // i ∈ S k},
      ∀ f t, C.W i f t = (e f (σ t).1).1 i) ∧
    ∀ i j, i ≠ j → ∃ τ : Fin (C.msgLen i j) ≃ {k : Fin m // i ∈ S k ∧ j ∈ S k},
      ∀ f t, C.S i j (C.W i f) t = (e f (τ t).1).1 i

/-- **Main theorem.** Let `n ≥ 2` and let `L` be a family of groups of nodes that contains the group
of all nodes.

* The incidence matrix of `L` is totally unimodular if and only if, for every `q ≥ 2` and all
  nonnegative real budgets, the budgets are `q`-achievable exactly when they satisfy the linear
  conditions.
* (a) If the matrix is totally unimodular and `q ≥ 2`, nonnegative integral data and budgets `B T ≥ 0`
  that satisfy the conditions are met by a superposition of `R` single-parity layers with block
  length 1, with exact file size and storage, and nonnegative rational budgets that satisfy the
  conditions are met by a superposition of layers for some block length `N`.
* (b) If the matrix is not totally unimodular, some nonnegative rational budgets with `F > 0` satisfy
  the conditions but are not `q`-achievable for any `q ≥ 2`. -/
theorem group_budget_iff_totallyUnimodular (n : ℕ) (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hV : Finset.univ ∈ L) :
    ((incidence L).IsTotallyUnimodular ↔
      ∀ q : ℕ, 2 ≤ q → ∀ (α : Fin n → ℝ) (B : Finset (Fin n) → ℝ) (F : ℝ),
        (∀ i, 0 ≤ α i) → (∀ T ∈ L, 0 ≤ B T) → 0 ≤ F →
        (Achievable q L α B F ↔ Conditions L α B F)) ∧
    ((incidence L).IsTotallyUnimodular → ∀ q : ℕ, 2 ≤ q →
      (∀ (a : Fin n → ℕ) (R F : ℕ) (B : Finset (Fin n) → ℝ),
        (∀ T ∈ L, 0 ≤ B T) → (∀ i, a i ≤ R) → F + R = ∑ i, a i →
        TrafficBound L B (fun i => (a i : ℝ)) R →
        ∃ (S : Fin R → Finset (Fin n)) (C : ExactRepairCode n q),
          IsLayerSuperposition C S ∧ C.fileSize = F ∧ (∀ i, C.len i = a i) ∧
          ∀ T ∈ L, C.traffic T ≤ B T) ∧
      (∀ (α : Fin n → ℚ) (B : Finset (Fin n) → ℚ) (F : ℚ),
        (∀ i, 0 ≤ α i) → (∀ T ∈ L, 0 ≤ B T) → 0 ≤ F →
        Conditions L (fun i => (α i : ℝ)) (fun T => (B T : ℝ)) F →
        ∃ (N m : ℕ) (S : Fin m → Finset (Fin n)) (C : ExactRepairCode n q),
          0 < N ∧ IsLayerSuperposition C S ∧ C.fileSize = N * (F : ℝ) ∧
          (∀ i, (C.len i : ℝ) ≤ N * (α i : ℝ)) ∧
          ∀ T ∈ L, C.traffic T ≤ N * (B T : ℝ))) ∧
    (¬ (incidence L).IsTotallyUnimodular →
      ∃ (α : Fin n → ℚ) (B : Finset (Fin n) → ℚ) (F : ℚ),
        (∀ i, 0 ≤ α i) ∧ (∀ T ∈ L, 0 ≤ B T) ∧ 0 < F ∧
        Conditions L (fun i => (α i : ℝ)) (fun T => (B T : ℝ)) F ∧
        ∀ q : ℕ, 2 ≤ q →
          ¬ Achievable q L (fun i => (α i : ℝ)) (fun T => (B T : ℝ)) F) := by
  sorry

/-- **(i) ⇔ (ii).** Let `n ≥ 2` and let `L` contain the group of all nodes. The incidence matrix of
`L` is totally unimodular if and only if the linear conditions describe the achievable budgets for
every alphabet size `q ≥ 2` and all nonnegative real budgets. -/
theorem totallyUnimodular_iff_achievable_iff_conditions (n : ℕ) (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hV : Finset.univ ∈ L) :
    (incidence L).IsTotallyUnimodular ↔
      ∀ q : ℕ, 2 ≤ q → ∀ (α : Fin n → ℝ) (B : Finset (Fin n) → ℝ) (F : ℝ),
        (∀ i, 0 ≤ α i) → (∀ T ∈ L, 0 ≤ B T) → 0 ≤ F →
        (Achievable q L α B F ↔ Conditions L α B F) := by
  sorry

/-- **Part (a), integral data.** Let `n ≥ 2` and `q ≥ 2`, and let `L` contain the group of all nodes.
If the incidence matrix is totally unimodular, nonnegative integral data `a`, `R`, `F` and budgets
`B T ≥ 0` that satisfy the conditions are met by a superposition of `R` single-parity layers, with
file size exactly `F`, storage length exactly `a i` at node `i`, and traffic at most `B T` in every
group `T` of `L`. -/
theorem integral_data_layers (n : ℕ) (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hV : Finset.univ ∈ L)
    (hL : (incidence L).IsTotallyUnimodular) (q : ℕ) (hq : 2 ≤ q)
    (a : Fin n → ℕ) (R F : ℕ) (B : Finset (Fin n) → ℝ) (hB : ∀ T ∈ L, 0 ≤ B T)
    (haR : ∀ i, a i ≤ R) (hF : F + R = ∑ i, a i)
    (hT : TrafficBound L B (fun i => (a i : ℝ)) R) :
    ∃ (S : Fin R → Finset (Fin n)) (C : ExactRepairCode n q),
      IsLayerSuperposition C S ∧ C.fileSize = F ∧ (∀ i, C.len i = a i) ∧
      ∀ T ∈ L, C.traffic T ≤ B T := by
  sorry

/-- **Part (a), rational data.** Let `n ≥ 2` and `q ≥ 2`, and let `L` contain the group of all nodes.
If the incidence matrix is totally unimodular, nonnegative rational budgets that satisfy the
conditions are met by a superposition of single-parity layers after multiplication by some positive
integer `N`. The file size is then exactly `N * F`. -/
theorem rational_data_layers (n : ℕ) (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hV : Finset.univ ∈ L)
    (hL : (incidence L).IsTotallyUnimodular) (q : ℕ) (hq : 2 ≤ q)
    (α : Fin n → ℚ) (B : Finset (Fin n) → ℚ) (F : ℚ)
    (hα : ∀ i, 0 ≤ α i) (hB : ∀ T ∈ L, 0 ≤ B T) (hF : 0 ≤ F)
    (hC : Conditions L (fun i => (α i : ℝ)) (fun T => (B T : ℝ)) F) :
    ∃ (N m : ℕ) (S : Fin m → Finset (Fin n)) (C : ExactRepairCode n q),
      0 < N ∧ IsLayerSuperposition C S ∧ C.fileSize = N * (F : ℝ) ∧
      (∀ i, (C.len i : ℝ) ≤ N * (α i : ℝ)) ∧
      ∀ T ∈ L, C.traffic T ≤ N * (B T : ℝ) := by
  sorry

/-- **Part (b).** Let `n ≥ 2`. If `L` contains the group of all nodes and its incidence matrix is not
totally unimodular, there are nonnegative rational budgets with `F > 0` that satisfy the conditions
but are not `q`-achievable for any `q ≥ 2`, by any codes, linear or not, and not even in the limit. -/
theorem exists_rational_not_achievable (n : ℕ) (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hV : Finset.univ ∈ L)
    (hL : ¬ (incidence L).IsTotallyUnimodular) :
    ∃ (α : Fin n → ℚ) (B : Finset (Fin n) → ℚ) (F : ℚ),
      (∀ i, 0 ≤ α i) ∧ (∀ T ∈ L, 0 ≤ B T) ∧ 0 < F ∧
      Conditions L (fun i => (α i : ℝ)) (fun T => (B T : ℝ)) F ∧
      ∀ q : ℕ, 2 ≤ q →
        ¬ Achievable q L (fun i => (α i : ℝ)) (fun T => (B T : ℝ)) F := by
  sorry

/-- **The conditions are necessary for every family.** Let `n ≥ 2` and `q ≥ 2`. For every family `L`
that contains the group of all nodes, with a totally unimodular incidence matrix or not, nonnegative
`q`-achievable budgets satisfy the linear conditions. -/
theorem conditions_of_achievable (n : ℕ) (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hV : Finset.univ ∈ L) (q : ℕ) (hq : 2 ≤ q)
    (α : Fin n → ℝ) (B : Finset (Fin n) → ℝ) (F : ℝ)
    (hα : ∀ i, 0 ≤ α i) (hB : ∀ T ∈ L, 0 ≤ B T) (hF : 0 ≤ F)
    (h : Achievable q L α B F) : Conditions L α B F := by
  sorry

/-- **Superpositions of layers.** For `q ≥ 2`, every list of nonempty sets has a superposition of
single-parity layers that is an exact-repair code. Its file size is `∑ k, (|S k| - 1)`, node `i` stores
one symbol for each `k` with `i ∈ S k`, and the traffic in `T` is
`∑ k, |S k ∩ T| (|S k ∩ T| - 1) / 2`. One layer is the case `m = 1`. -/
theorem layerSuperposition_exists_and_measures (n q m : ℕ) (hq : 2 ≤ q)
    (S : Fin m → Finset (Fin n)) (hS : ∀ k, (S k).Nonempty) :
    (∃ C : ExactRepairCode n q, IsLayerSuperposition C S) ∧
    ∀ C : ExactRepairCode n q, IsLayerSuperposition C S →
      C.fileSize = ∑ k, (((S k).card : ℝ) - 1) ∧
      (∀ i, C.len i = (Finset.univ.filter fun k => i ∈ S k).card) ∧
      ∀ T : Finset (Fin n),
        C.traffic T = ∑ k, ((S k ∩ T).card : ℝ) * (((S k ∩ T).card : ℝ) - 1) / 2 := by
  sorry

end UnimodularTrafficBudgetsForExactRepair
