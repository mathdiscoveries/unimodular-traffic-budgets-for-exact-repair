/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnimodularTrafficBudgetsForExactRepair.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Integral rounding for totally unimodular systems

If the incidence matrix of `L` is totally unimodular, every real vector can be rounded to an integral
vector that moves no coordinate and no sum over a set of `L` past the neighbouring integers. This is the
integrality theorem of Hoffman and Kruskal in the form used here. Repeated rounding splits an integral
vector with entries between `0` and `ρ` into `ρ` vectors with entries 0 and 1 and balanced sums.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

open Matrix

/-- A matrix with trivial kernel has an invertible square submatrix that uses all columns. -/
theorem exists_det_ne_zero {m : Type} {n : ℕ} (A : Matrix m (Fin n) ℝ)
    (h : ∀ v : Fin n → ℝ, (∀ k, ∑ j, A k j * v j = 0) → v = 0) :
    ∃ f : Fin n → m, Function.Injective f ∧ (A.submatrix f id).det ≠ 0 := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ (fun k => A k)
  have : Finite κ := hli.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  have h1 : Fintype.card κ ≤ n := by simpa using hli.fintype_card_le_finrank
  have h2 : n ≤ Fintype.card κ := by
    have hinj : Function.Injective (A.submatrix a id).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      refine h v fun k => ?_
      have hk : A k ∈ Submodule.span ℝ (Set.range ((fun k => A k) ∘ a)) := by
        rw [hsp]
        exact Submodule.subset_span ⟨k, rfl⟩
      have h3 : ∀ w ∈ Submodule.span ℝ (Set.range ((fun k => A k) ∘ a)),
          ∑ j, w j * v j = 0 := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨c, rfl⟩ := hw
          exact congrFun hv c
        | zero => simp
        | add w w' _ _ e e' =>
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e, e', add_zero]
        | smul c w _ e =>
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, e, mul_zero]
      exact h3 _ hk
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq (le_antisymm h1 h2)).symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have h4 : LinearIndependent ℝ (A.submatrix (a ∘ e) id).row := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (linearIndependent_row_iff_isUnit.1 h4)).ne_zero

/-- Integral rounding for a totally unimodular matrix that contains the unit rows. -/
theorem exists_integral_rounding {m : Type} [Fintype m] {n : ℕ} (A : Matrix m (Fin n) ℤ)
    (hA : A.IsTotallyUnimodular) (hid : ∀ i, ∃ k, ∀ j, A k j = if j = i then 1 else 0)
    (x : Fin n → ℝ) :
    ∃ z : Fin n → ℤ, ∀ k, ⌊∑ j, (A k j : ℝ) * x j⌋ ≤ ∑ j, A k j * z j ∧
      ∑ j, A k j * z j ≤ ⌈∑ j, (A k j : ℝ) * x j⌉ := by
  classical
  induction hN : (Finset.univ.filter fun k => ¬∃ c : ℤ, ∑ j, (A k j : ℝ) * x j = c).card
    using Nat.strong_induction_on generalizing x with
  | _ N ih =>
  by_cases hker : ∀ v : Fin n → ℝ,
      (∀ k, (∃ c : ℤ, ∑ j, (A k j : ℝ) * x j = c) → ∑ j, (A k j : ℝ) * v j = 0) → v = 0
  · obtain ⟨f, hf, hdet⟩ := exists_det_ne_zero
      (Matrix.of fun (k : {k // ∃ c : ℤ, ∑ j, (A k j : ℝ) * x j = c}) j => (A k.1 j : ℝ))
      fun v hv => hker v fun k hk => hv ⟨k, hk⟩
    set D : Matrix (Fin n) (Fin n) ℤ := A.submatrix (fun i => (f i).1) id with hD
    have hD0 : D.det ≠ 0 := by
      intro h0
      apply hdet
      have h1 : ((D.det : ℤ) : ℝ) = 0 := by rw [h0, Int.cast_zero]
      rw [Int.cast_det] at h1
      exact h1
    have hDu : IsUnit D.det := by
      obtain ⟨s, hs⟩ := hA n (fun i => (f i).1) id
        (fun i j hij => hf (Subtype.ext hij)) fun _ _ hij => hij
      change (s : ℤ) = D.det at hs
      rw [← hs] at hD0 ⊢
      cases s with
      | zero => exact absurd rfl hD0
      | neg => exact isUnit_one.neg
      | pos => exact isUnit_one
    have hE := Matrix.nonsing_inv_mul D hDu
    choose w hw using fun i => (f i).2
    have hz : ∀ j, ((∑ i, D⁻¹ j i * w i : ℤ) : ℝ) = x j := by
      intro j
      have h1 : ∀ l, ∑ i, ((D⁻¹ j i : ℤ) : ℝ) * (D i l : ℝ) = if j = l then 1 else 0 := by
        intro l
        have h2 := congrFun (congrFun hE j) l
        rw [Matrix.mul_apply, Matrix.one_apply] at h2
        exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h2
      push_cast
      calc ∑ i, ((D⁻¹ j i : ℤ) : ℝ) * (w i : ℝ)
          = ∑ i, ∑ l, ((D⁻¹ j i : ℤ) : ℝ) * (D i l : ℝ) * x l := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hw i, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => (mul_assoc ..).symm
        _ = ∑ l, (if j = l then 1 else 0) * x l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.sum_mul, h1]
        _ = x j := by simp
    refine ⟨fun j => ∑ i, D⁻¹ j i * w i, fun k => ?_⟩
    have h3 : ∑ j, (A k j : ℝ) * x j = ((∑ j, A k j * ∑ i, D⁻¹ j i * w i : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul, hz]
    rw [h3, Int.floor_intCast, Int.ceil_intCast]
    exact ⟨le_rfl, le_rfl⟩
  · push Not at hker
    obtain ⟨v, hv, hv0⟩ := hker
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    obtain ⟨k₀, hk₀⟩ := hid i
    have hk₀v : ∑ j, (A k₀ j : ℝ) * v j ≠ 0 := by
      have h1 : ∑ j, (A k₀ j : ℝ) * v j = v i := by simp [hk₀]
      rw [h1]
      exact hi
    let τ : m → ℝ := fun k => if 0 < ∑ j, (A k j : ℝ) * v j then
      (⌈∑ j, (A k j : ℝ) * x j⌉ - ∑ j, (A k j : ℝ) * x j) / ∑ j, (A k j : ℝ) * v j else
      (⌊∑ j, (A k j : ℝ) * x j⌋ - ∑ j, (A k j : ℝ) * x j) / ∑ j, (A k j : ℝ) * v j
    obtain ⟨k₁, hk₁, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun k => ∑ j, (A k j : ℝ) * v j ≠ 0) τ
      ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀v⟩⟩
    have hk₁v := (Finset.mem_filter.1 hk₁).2
    have hτ : 0 ≤ τ k₁ := by
      by_cases h1 : 0 < ∑ j, (A k₁ j : ℝ) * v j
      · simp only [τ, ite_eq_left h1]
        exact div_nonneg (sub_nonneg.2 (Int.le_ceil _)) h1.le
      · simp only [τ, ite_eq_right h1]
        exact div_nonneg_of_nonpos (sub_nonpos.2 (Int.floor_le _)) (not_lt.1 h1)
    have hrow : ∀ k, ∑ j, (A k j : ℝ) * (x j + τ k₁ * v j) =
        ∑ j, (A k j : ℝ) * x j + τ k₁ * ∑ j, (A k j : ℝ) * v j := by
      intro k
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hbd : ∀ k, (⌊∑ j, (A k j : ℝ) * x j⌋ : ℝ) ≤ ∑ j, (A k j : ℝ) * (x j + τ k₁ * v j) ∧
        ∑ j, (A k j : ℝ) * (x j + τ k₁ * v j) ≤ ⌈∑ j, (A k j : ℝ) * x j⌉ := by
      intro k
      rw [hrow]
      have hfl := Int.floor_le (∑ j, (A k j : ℝ) * x j)
      have hcl := Int.le_ceil (∑ j, (A k j : ℝ) * x j)
      rcases lt_trichotomy (∑ j, (A k j : ℝ) * v j) 0 with h1 | h1 | h1
      · have h2 := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.ne⟩)
        have h3 : τ k = (⌊∑ j, (A k j : ℝ) * x j⌋ - ∑ j, (A k j : ℝ) * x j) /
          ∑ j, (A k j : ℝ) * v j := ite_eq_right h1.not_gt
        rw [h3, le_div_iff_of_neg h1] at h2
        have h4 := mul_nonpos_of_nonneg_of_nonpos hτ h1.le
        exact ⟨by linarith, by linarith⟩
      · rw [h1, mul_zero, add_zero]
        exact ⟨hfl, hcl⟩
      · have h2 := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.ne'⟩)
        have h3 : τ k = (⌈∑ j, (A k j : ℝ) * x j⌉ - ∑ j, (A k j : ℝ) * x j) /
          ∑ j, (A k j : ℝ) * v j := ite_eq_left h1
        rw [h3, le_div_iff₀ h1] at h2
        have h4 := mul_nonneg hτ h1.le
        exact ⟨by linarith, by linarith⟩
    have hnew : ∃ c : ℤ, ∑ j, (A k₁ j : ℝ) * (x j + τ k₁ * v j) = c := by
      by_cases h1 : 0 < ∑ j, (A k₁ j : ℝ) * v j
      · refine ⟨⌈∑ j, (A k₁ j : ℝ) * x j⌉, ?_⟩
        have h3 : τ k₁ = (⌈∑ j, (A k₁ j : ℝ) * x j⌉ - ∑ j, (A k₁ j : ℝ) * x j) /
          ∑ j, (A k₁ j : ℝ) * v j := ite_eq_left h1
        rw [hrow, h3, div_mul_cancel₀ _ hk₁v]
        ring
      · refine ⟨⌊∑ j, (A k₁ j : ℝ) * x j⌋, ?_⟩
        have h3 : τ k₁ = (⌊∑ j, (A k₁ j : ℝ) * x j⌋ - ∑ j, (A k₁ j : ℝ) * x j) /
          ∑ j, (A k₁ j : ℝ) * v j := ite_eq_right h1
        rw [hrow, h3, div_mul_cancel₀ _ hk₁v]
        ring
    obtain ⟨z, hz⟩ := ih _ (by
      rw [← hN]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨k₁, ?_, ?_⟩)
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, fun hc => hk.2 ?_⟩
        rw [hrow, hv k hc, mul_zero, add_zero]
        exact hc
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hc => hk₁v (hv k₁ hc)⟩
      · exact fun hk => (Finset.mem_filter.1 hk).2 hnew) (fun j => x j + τ k₁ * v j) rfl
    exact ⟨z, fun k => ⟨(Int.le_floor.2 (hbd k).1).trans (hz k).1,
      (hz k).2.trans (Int.ceil_le.2 (hbd k).2)⟩⟩

variable {n : ℕ} {L : Finset (Finset (Fin n))}

/-- Integral rounding for the sets of `L`, if the incidence matrix of `L` is totally unimodular. -/
theorem exists_rounding (hL : (incidence L).IsTotallyUnimodular) (x : Fin n → ℝ) :
    ∃ z : Fin n → ℤ, (∀ i, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌈x i⌉) ∧
      ∀ T ∈ L, ⌊∑ i ∈ T, x i⌋ ≤ ∑ i ∈ T, z i ∧ ∑ i ∈ T, z i ≤ ⌈∑ i ∈ T, x i⌉ := by
  classical
  obtain ⟨z, hz⟩ := exists_integral_rounding
    (Matrix.fromRows (incidence L) (1 : Matrix (Fin n) (Fin n) ℤ))
    ((Matrix.fromRows_one_isTotallyUnimodular_iff _).2 hL)
    (fun i => ⟨Sum.inr i, fun j => by simp [Matrix.one_apply, eq_comm]⟩) x
  refine ⟨z, fun i => ?_, fun T hT => ?_⟩
  · have h := hz (Sum.inr i)
    simpa [Matrix.one_apply] using h
  · have h := hz (Sum.inl ⟨T, hT⟩)
    simpa [incidence] using h

/-- The rounding of a quotient, in terms of integers. -/
theorem rounding_bounds {A z : ℤ} {d : ℕ} (hd : 0 < d) (h1 : ⌊(A : ℝ) / d⌋ ≤ z)
    (h2 : z ≤ ⌈(A : ℝ) / d⌉) (c : ℤ) :
    ((d : ℤ) * c ≤ A → c ≤ z) ∧ (A ≤ (d : ℤ) * c → z ≤ c) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · intro h
    refine le_trans (Int.le_floor.2 ?_) h1
    rw [le_div_iff₀ hd', mul_comm]
    exact_mod_cast h
  · intro h
    refine h2.trans (Int.ceil_le.2 ?_)
    rw [div_le_iff₀ hd', mul_comm]
    exact_mod_cast h

/-- If the incidence matrix of `L` is totally unimodular, an integral vector with entries between `0`
and `ρ` splits into `ρ` sets that share the sum over each `T` in `L` as evenly as possible. -/
theorem exists_balanced_sets (hL : (incidence L).IsTotallyUnimodular)
    (l : Finset (Fin n) → ℤ) (ρ : ℕ) (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ ρ)
    (haT : ∀ T ∈ L, (ρ : ℤ) * l T ≤ ∑ i ∈ T, a i ∧ ∑ i ∈ T, a i ≤ ρ * (l T + 1)) :
    ∃ S : Fin ρ → Finset (Fin n), (∀ i, a i = ∑ k, if i ∈ S k then 1 else 0) ∧
      ∀ k, ∀ T ∈ L, l T ≤ (S k ∩ T).card ∧ ((S k ∩ T).card : ℤ) ≤ l T + 1 := by
  classical
  induction ρ generalizing a with
  | zero =>
    refine ⟨Fin.elim0, fun i => ?_, fun k => k.elim0⟩
    have h := ha i
    simp only [Nat.cast_zero] at h
    simpa using le_antisymm h.2 h.1
  | succ ρ ih =>
    obtain ⟨z, hz, hzT⟩ := exists_rounding hL fun i => (a i : ℝ) / ((ρ + 1 : ℕ) : ℝ)
    have hb : ∀ i c, _ := fun i c => rounding_bounds ρ.succ_pos (hz i).1 (hz i).2 c
    have hbT : ∀ T ∈ L, ∀ c : ℤ, (((ρ + 1 : ℕ) : ℤ) * c ≤ ∑ i ∈ T, a i → c ≤ ∑ i ∈ T, z i) ∧
        (∑ i ∈ T, a i ≤ ((ρ + 1 : ℕ) : ℤ) * c → ∑ i ∈ T, z i ≤ c) := by
      intro T hT c
      have h := hzT T hT
      rw [← Finset.sum_div, ← Int.cast_sum] at h
      exact rounding_bounds ρ.succ_pos h.1 h.2 c
    push_cast at hb hbT ha haT
    have hz01 : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := fun i =>
      ⟨(hb i 0).1 (by linarith [(ha i).1]), (hb i 1).2 (by linarith [(ha i).2])⟩
    have hzl : ∀ T ∈ L, l T ≤ ∑ i ∈ T, z i ∧ ∑ i ∈ T, z i ≤ l T + 1 := fun T hT =>
      ⟨(hbT T hT _).1 (haT T hT).1, (hbT T hT _).2 (haT T hT).2⟩
    obtain ⟨S, hS, hST⟩ := ih (fun i => a i - z i) (fun i => by
        have h1 := ha i
        have h2 := hz01 i
        have h3 : a i ≤ 0 → z i ≤ 0 := fun h => (hb i 0).2 (by linarith)
        have h4 : (ρ : ℤ) + 1 ≤ a i → 1 ≤ z i := fun h => (hb i 1).1 (by linarith)
        omega) (fun T hT => by
        have h1 := haT T hT
        have h2 := hzl T hT
        rw [Finset.sum_sub_distrib]
        constructor
        · by_cases h3 : ∑ i ∈ T, a i ≤ ((ρ : ℤ) + 1) * l T
          · linarith [(hbT T hT _).2 h3]
          · linarith
        · by_cases h3 : ((ρ : ℤ) + 1) * (l T + 1) ≤ ∑ i ∈ T, a i
          · linarith [(hbT T hT _).1 h3]
          · linarith)
    have hmem : ∀ i, (if i ∈ Finset.univ.filter (fun i => z i = 1) then (1 : ℤ) else 0) = z i := by
      intro i
      have h1 := hz01 i
      by_cases h2 : z i = 1
      · rw [ite_eq_left (by simpa using h2), h2]
      · rw [ite_eq_right (by simpa using h2)]
        omega
    refine ⟨Fin.cons (Finset.univ.filter fun i => z i = 1) S, fun i => ?_, fun k => ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hmem, ← hS]
      ring
    · refine Fin.cases ?_ (fun k => ?_) k
      · intro T hT
        have h1 : (((Finset.univ.filter fun i => z i = 1) ∩ T).card : ℤ) = ∑ i ∈ T, z i := by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
          push_cast
          exact Finset.sum_congr rfl fun i _ => hmem i
        rw [Fin.cons_zero, h1]
        exact hzl T hT
      · rw [Fin.cons_succ]
        exact hST k

end UnimodularTrafficBudgetsForExactRepair
