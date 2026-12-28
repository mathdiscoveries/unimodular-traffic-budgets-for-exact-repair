/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnimodularTrafficBudgetsForExactRepair.Obstruction
public import UnimodularTrafficBudgetsForExactRepair.Sufficiency

/-!
# The main theorem

The parts proved in the other modules are assembled.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

/-- **(i) ⇔ (ii).** Let `n ≥ 2` and let `L` contain the group of all nodes. The incidence matrix of
`L` is totally unimodular if and only if the linear conditions describe the achievable budgets for
every alphabet size `q ≥ 2` and all nonnegative real budgets. -/
theorem totallyUnimodular_iff_achievable_iff_conditions (n : ℕ) (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hV : Finset.univ ∈ L) :
    (incidence L).IsTotallyUnimodular ↔
      ∀ q : ℕ, 2 ≤ q → ∀ (α : Fin n → ℝ) (B : Finset (Fin n) → ℝ) (F : ℝ),
        (∀ i, 0 ≤ α i) → (∀ T ∈ L, 0 ≤ B T) → 0 ≤ F →
        (Achievable q L α B F ↔ Conditions L α B F) := by
  refine ⟨fun hL q hq α B F hα hB hF => ⟨conditions_of_achievable n hn L hV q hq α B F hα hB hF,
    achievable_of_conditions hn hV hL hq hα hB⟩, fun h => ?_⟩
  by_contra hL
  obtain ⟨α, B, F, hα, hB, hF, hC, hA⟩ := exists_rational_not_achievable n hn L hV hL
  exact hA 2 le_rfl ((h 2 le_rfl _ _ _ (fun i => by exact_mod_cast hα i)
    (fun T hT => by exact_mod_cast hB T hT) (by exact_mod_cast hF.le)).2 hC)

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
  exact ⟨totallyUnimodular_iff_achievable_iff_conditions n hn L hV,
    fun hL q hq => ⟨integral_data_layers n hn L hV hL q hq,
      rational_data_layers n hn L hV hL q hq⟩,
    exists_rational_not_achievable n hn L hV⟩

end UnimodularTrafficBudgetsForExactRepair
