/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Entropy on a finite set with positive weights

A random variable is a function on a finite set `Ω` whose points have positive weights `p`. Its entropy
(natural logarithm) depends only on the partition of `Ω` into level sets. This file proves the Shannon
inequalities and constructs a copy of a random variable that is conditionally independent of the rest.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

/-- `X` determines `Y`. -/
def Det {Ω : Type} {α β : Type*} (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ ω ω', X ω = X ω' → Y ω = Y ω'

section

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {α β γ ζ : Type*}

open Classical in
/-- The weight of the level set of `X` through `ω`. -/
noncomputable def cls (p : Ω → ℝ) (X : Ω → α) (ω : Ω) : ℝ :=
  ∑ ω', if X ω' = X ω then p ω' else 0

/-- The entropy of `X`. -/
noncomputable def ent (p : Ω → ℝ) (X : Ω → α) : ℝ :=
  ∑ ω, p ω * -Real.log (cls p X ω)

/-- The entropy of `X` given `Z`. -/
noncomputable def condEnt (p : Ω → ℝ) (X : Ω → α) (Z : Ω → ζ) : ℝ :=
  ent p (fun ω => (X ω, Z ω)) - ent p Z

open Classical in
/-- The map `π` sends the weights `p'` to the weights `p`. -/
def IsPush (p' : Ω' → ℝ) (π : Ω' → Ω) (p : Ω → ℝ) : Prop :=
  ∀ ω, (∑ ω', if π ω' = ω then p' ω' else 0) = p ω

variable {p : Ω → ℝ} {p' : Ω' → ℝ}

theorem ite_iff {P Q : Prop} (d : Decidable P) (d' : Decidable Q) (h : P ↔ Q) (a b : ℝ) :
    @ite ℝ P d a b = @ite ℝ Q d' a b := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h.1 hP)]
  · rw [ite_eq_right hP, ite_eq_right fun hQ => hP (h.2 hQ)]

theorem cls_eq_sum (X : Ω → α) (ω : Ω) [∀ ω', Decidable (X ω' = X ω)] :
    cls p X ω = ∑ ω', if X ω' = X ω then p ω' else 0 :=
  Finset.sum_congr rfl fun _ _ => ite_iff _ _ Iff.rfl _ _

theorem cls_congr {X : Ω → α} {Y : Ω → β} (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') (ω : Ω) :
    cls p X ω = cls p Y ω :=
  Finset.sum_congr rfl fun ω' _ => ite_iff _ _ (h ω' ω) _ _

theorem cls_eq_of_eq {X : Ω → α} {ω ω' : Ω} (h : X ω = X ω') : cls p X ω = cls p X ω' := by
  unfold cls
  rw [h]

theorem ent_congr {X : Ω → α} {Y : Ω → β} (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') :
    ent p X = ent p Y :=
  Finset.sum_congr rfl fun ω _ => by rw [cls_congr h]

theorem condEnt_congr {X : Ω → α} {Y : Ω → β} {Z : Ω → ζ} {Z' : Ω → γ}
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω')
    (h' : ∀ ω ω', Z ω = Z ω' → (X ω = X ω' ↔ Y ω = Y ω')) :
    condEnt p X Z = condEnt p Y Z' := by
  unfold condEnt
  rw [ent_congr h, ent_congr (X := fun ω => (X ω, Z ω)) (Y := fun ω => (Y ω, Z' ω))]
  intro ω ω'
  simp only [Prod.mk.injEq, ← h ω ω']
  exact ⟨fun hh => ⟨(h' ω ω' hh.2).1 hh.1, hh.2⟩, fun hh => ⟨(h' ω ω' hh.2).2 hh.1, hh.2⟩⟩

theorem cls_pos (hp : ∀ ω, 0 < p ω) (X : Ω → α) (ω : Ω) : 0 < cls p X ω := by
  classical
  unfold cls
  refine Finset.sum_pos' (fun ω' _ => ?_) ⟨ω, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (hp ω').le
    · exact le_rfl
  · rw [ite_eq_left rfl]
    exact hp ω

theorem cls_le (hp : ∀ ω, 0 < p ω) {X : Ω → α} {Y : Ω → β} (h : Det X Y) (ω : Ω) :
    cls p X ω ≤ cls p Y ω := by
  classical
  unfold cls
  refine Finset.sum_le_sum fun ω' _ => ?_
  by_cases hX : X ω' = X ω
  · rw [ite_eq_left hX, ite_eq_left (h _ _ hX)]
  · rw [ite_eq_right hX]
    split_ifs
    · exact (hp ω').le
    · exact le_rfl

theorem ent_mono (hp : ∀ ω, 0 < p ω) {X : Ω → α} {Y : Ω → β} (h : Det X Y) :
    ent p Y ≤ ent p X :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log (cls_pos hp X ω) (cls_le hp h ω))) (hp ω).le

theorem condEnt_nonneg (hp : ∀ ω, 0 < p ω) (X : Ω → α) (Z : Ω → ζ) : 0 ≤ condEnt p X Z :=
  sub_nonneg.mpr (ent_mono hp fun _ _ h => (Prod.mk.inj h).2)

theorem sum_class_le_one (V : Ω → α) (c : α) [∀ ω, Decidable (V ω = c)] :
    (∑ ω, if V ω = c then p ω / cls p V ω else 0) ≤ 1 := by
  by_cases h : ∃ ω₀, V ω₀ = c
  · obtain ⟨ω₀, rfl⟩ := h
    have h1 : ∀ ω, (if V ω = V ω₀ then p ω / cls p V ω else 0) =
        (if V ω = V ω₀ then p ω else 0) / cls p V ω₀ := by
      intro ω
      by_cases hω : V ω = V ω₀
      · rw [ite_eq_left hω, ite_eq_left hω, cls_eq_of_eq hω]
      · rw [ite_eq_right hω, ite_eq_right hω, zero_div]
    rw [Finset.sum_congr rfl fun ω _ => h1 ω, ← Finset.sum_div,
      ← cls_eq_sum]
    exact div_self_le_one _
  · push Not at h
    rw [Finset.sum_eq_zero fun ω _ => ite_eq_right (h ω)]
    exact zero_le_one

open Classical in
theorem sum_product_classes (hp : ∀ ω, 0 < p ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → ζ) :
    ∑ ω, p ω * (cls p (fun ω => (X ω, Z ω)) ω * cls p (fun ω => (Y ω, Z ω)) ω /
      (cls p (fun ω => (X ω, Y ω, Z ω)) ω * cls p Z ω)) ≤ ∑ ω, p ω := by
  have hP := cls_pos hp fun ω => (X ω, Y ω, Z ω)
  have hQ := cls_pos hp Z
  have h1 : ∀ ω, p ω * (cls p (fun ω => (X ω, Z ω)) ω * cls p (fun ω => (Y ω, Z ω)) ω /
      (cls p (fun ω => (X ω, Y ω, Z ω)) ω * cls p Z ω)) =
      ∑ a, ∑ b, (if (X a, Z a) = (X ω, Z ω) then p a else 0) *
        (if (Y b, Z b) = (Y ω, Z ω) then p b else 0) *
        (p ω / (cls p (fun ω => (X ω, Y ω, Z ω)) ω * cls p Z ω)) := by
    intro ω
    have h2 : (∑ a, ∑ b, (if (X a, Z a) = (X ω, Z ω) then p a else 0) *
        (if (Y b, Z b) = (Y ω, Z ω) then p b else 0) *
        (p ω / (cls p (fun ω => (X ω, Y ω, Z ω)) ω * cls p Z ω))) =
        cls p (fun ω => (X ω, Z ω)) ω * cls p (fun ω => (Y ω, Z ω)) ω *
        (p ω / (cls p (fun ω => (X ω, Y ω, Z ω)) ω * cls p Z ω)) := by
      rw [cls_eq_sum fun ω => (X ω, Z ω), cls_eq_sum fun ω => (Y ω, Z ω), Finset.sum_mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
    rw [h2]
    ring
  rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  have h3 : ∀ b, (∑ ω, (if (X a, Z a) = (X ω, Z ω) then p a else 0) *
        (if (Y b, Z b) = (Y ω, Z ω) then p b else 0) *
        (p ω / (cls p (fun ω => (X ω, Y ω, Z ω)) ω * cls p Z ω))) ≤
      p a / cls p Z a * if Z b = Z a then p b else 0 := by
    intro b
    by_cases hab : Z b = Z a
    · rw [ite_eq_left hab]
      have h4 : ∀ ω, (if (X a, Z a) = (X ω, Z ω) then p a else 0) *
          (if (Y b, Z b) = (Y ω, Z ω) then p b else 0) *
          (p ω / (cls p (fun ω => (X ω, Y ω, Z ω)) ω * cls p Z ω)) ≤
          p a / cls p Z a * p b * if (X ω, Y ω, Z ω) = (X a, Y b, Z a) then
            p ω / cls p (fun ω => (X ω, Y ω, Z ω)) ω else 0 := by
        intro ω
        have hnn : 0 ≤ p a / cls p Z a * p b * if (X ω, Y ω, Z ω) = (X a, Y b, Z a) then
            p ω / cls p (fun ω => (X ω, Y ω, Z ω)) ω else 0 := by
          refine mul_nonneg (mul_nonneg (div_nonneg (hp a).le (hQ a).le) (hp b).le) ?_
          split_ifs
          · exact div_nonneg (hp ω).le (hP ω).le
          · exact le_rfl
        by_cases hx : (X a, Z a) = (X ω, Z ω)
        · by_cases hy : (Y b, Z b) = (Y ω, Z ω)
          · obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
            obtain ⟨hy1, -⟩ := Prod.mk.inj hy
            rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (by rw [hx1, hy1, hx2]), cls_eq_of_eq hx2]
            refine le_of_eq ?_
            have := (hP ω).ne'
            have := (hQ ω).ne'
            field_simp
          · rw [ite_eq_right hy, mul_zero, zero_mul]
            exact hnn
        · rw [ite_eq_right hx, zero_mul, zero_mul]
          exact hnn
      refine (Finset.sum_le_sum fun ω _ => h4 ω).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right
        (mul_nonneg (div_nonneg (hp a).le (hQ a).le) (hp b).le)
        (sum_class_le_one (fun ω => (X ω, Y ω, Z ω)) (X a, Y b, Z a))
    · rw [ite_eq_right hab, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun ω _ => ?_)
      by_cases hx : (X a, Z a) = (X ω, Z ω)
      · have hy : ¬(Y b, Z b) = (Y ω, Z ω) := fun hy =>
          hab ((Prod.mk.inj hy).2.trans (Prod.mk.inj hx).2.symm)
        rw [ite_eq_right hy, mul_zero, zero_mul]
      · rw [ite_eq_right hx, zero_mul, zero_mul]
  refine (Finset.sum_le_sum fun b _ => h3 b).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ (hQ a).ne'

/-- The strong subadditivity of the entropy. -/
theorem ent_submodular (hp : ∀ ω, 0 < p ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → ζ) :
    ent p (fun ω => (X ω, Y ω, Z ω)) + ent p Z ≤
      ent p (fun ω => (X ω, Z ω)) + ent p (fun ω => (Y ω, Z ω)) := by
  have key := sum_product_classes hp X Y Z
  have h1 : ∀ ω, p ω * (1 - cls p (fun ω => (X ω, Z ω)) ω * cls p (fun ω => (Y ω, Z ω)) ω /
      (cls p (fun ω => (X ω, Y ω, Z ω)) ω * cls p Z ω)) ≤
      p ω * -Real.log (cls p (fun ω => (X ω, Z ω)) ω) +
      p ω * -Real.log (cls p (fun ω => (Y ω, Z ω)) ω) -
      p ω * -Real.log (cls p (fun ω => (X ω, Y ω, Z ω)) ω) -
      p ω * -Real.log (cls p Z ω) := by
    intro ω
    have hP := cls_pos hp (fun ω => (X ω, Y ω, Z ω)) ω
    have hQ := cls_pos hp Z ω
    have hA := cls_pos hp (fun ω => (X ω, Z ω)) ω
    have hC := cls_pos hp (fun ω => (Y ω, Z ω)) ω
    have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hA hC) (mul_pos hP hQ))
    rw [Real.log_div (mul_pos hA hC).ne' (mul_pos hP hQ).ne', Real.log_mul hA.ne' hC.ne',
      Real.log_mul hP.ne' hQ.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (hp ω).le
    linarith
  have h2 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => h1 ω
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
  unfold ent
  linarith

/-- Conditioning on more reduces the entropy. -/
theorem condEnt_anti (hp : ∀ ω, 0 < p ω) (X : Ω → α) {Q : Ω → β} {Z : Ω → ζ} (h : Det Q Z) :
    condEnt p X Q ≤ condEnt p X Z := by
  have h1 := ent_submodular hp X Q Z
  have h2 : ent p (fun ω => (X ω, Q ω, Z ω)) = ent p fun ω => (X ω, Q ω) := by
    refine ent_congr fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    exact ⟨fun hh => ⟨hh.1, hh.2.1⟩, fun hh => ⟨hh.1, hh.2, h _ _ hh.2⟩⟩
  have h3 : ent p (fun ω => (Q ω, Z ω)) = ent p Q := by
    refine ent_congr fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, h _ _ hh⟩⟩
  unfold condEnt
  linarith

/-! ## Normalized weights -/

theorem ent_const (hs : ∑ ω, p ω = 1) (c : α) : ent p (fun _ => c) = 0 := by
  have h : ∀ ω, cls p (fun _ : Ω => c) ω = 1 := by
    intro ω
    unfold cls
    simpa using hs
  unfold ent
  exact Finset.sum_eq_zero fun ω _ => by rw [h ω, Real.log_one, neg_zero, mul_zero]

theorem condEnt_le_ent (hp : ∀ ω, 0 < p ω) (hs : ∑ ω, p ω = 1) (X : Ω → α) (Z : Ω → ζ) :
    condEnt p X Z ≤ ent p X := by
  have h1 := condEnt_anti hp X (Q := Z) (Z := fun _ => ()) fun _ _ _ => rfl
  have h2 : ent p (fun ω => (X ω, ())) = ent p X := ent_congr fun ω ω' => by simp
  have h3 : condEnt p X (fun _ => ()) = ent p X := by
    unfold condEnt
    rw [h2, ent_const hs, sub_zero]
  exact h1.trans_eq h3

theorem ent_nonneg (hp : ∀ ω, 0 < p ω) (hs : ∑ ω, p ω = 1) (X : Ω → α) : 0 ≤ ent p X :=
  (condEnt_nonneg hp X fun _ => ()).trans (condEnt_le_ent hp hs X _)

/-- A random variable with values in a finite set of size `K` has entropy at most `log K`. -/
theorem ent_le_log_card [Fintype β] [Nonempty β] (hp : ∀ ω, 0 < p ω) (hs : ∑ ω, p ω = 1)
    (X : Ω → β) : ent p X ≤ Real.log (Fintype.card β) := by
  classical
  have hK : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ ω, p ω / cls p X ω ≤ Fintype.card β := by
    have h2 : ∀ ω, p ω / cls p X ω = ∑ b, if X ω = b then p ω / cls p X ω else 0 := by
      intro ω
      simp
    rw [Finset.sum_congr rfl fun ω _ => h2 ω, Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun b _ => ?_).trans_eq (by simp)
    exact sum_class_le_one X b
  have h3 : ∀ ω, p ω * -Real.log (cls p X ω) ≤
      (Fintype.card β : ℝ)⁻¹ * (p ω / cls p X ω) + p ω * (Real.log (Fintype.card β) - 1) := by
    intro ω
    have hc := cls_pos hp X ω
    have h4 := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hc hK))
    rw [Real.log_inv, Real.log_mul hc.ne' hK.ne'] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (hp ω).le
    have h6 : p ω * (cls p X ω * (Fintype.card β : ℝ))⁻¹ =
        (Fintype.card β : ℝ)⁻¹ * (p ω / cls p X ω) := by
      field_simp
    rw [mul_sub, h6] at h5
    linarith
  have h7 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => h3 ω
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs] at h7
  have h8 : (Fintype.card β : ℝ)⁻¹ * ∑ ω, p ω / cls p X ω ≤ 1 := by
    rw [inv_mul_le_iff₀ hK, mul_one]
    exact h1
  unfold ent
  linarith

/-! ## Maps that preserve the weights -/

theorem IsPush.sum_comp {π : Ω' → Ω} (h : IsPush p' π p) (f : Ω → ℝ) :
    ∑ ω', p' ω' * f (π ω') = ∑ ω, p ω * f ω := by
  classical
  have h1 : ∀ ω, p ω * f ω = ∑ ω', if π ω' = ω then p' ω' * f (π ω') else 0 := by
    intro ω
    rw [← h ω, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hω : π ω' = ω
    · rw [ite_eq_left hω, ite_eq_left hω, hω]
    · rw [ite_eq_right hω, ite_eq_right hω, zero_mul]
  rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω' _ => by simp

open Classical in
theorem IsPush.sum_ite {π : Ω' → Ω} (h : IsPush p' π p) (P : Ω → Prop) :
    (∑ ω', if P (π ω') then p' ω' else 0) = ∑ ω, if P ω then p ω else 0 := by
  have h1 := h.sum_comp fun ω => if P ω then 1 else 0
  simpa only [mul_ite, mul_one, mul_zero] using h1

theorem isPush_id : IsPush p id p := by
  classical
  intro ω
  simp

omit [Fintype Ω] in
theorem IsPush.comp {Ω'' : Type} [Fintype Ω''] {p'' : Ω'' → ℝ} {τ : Ω'' → Ω'} {π : Ω' → Ω}
    (h : IsPush p' π p) (h' : IsPush p'' τ p') : IsPush p'' (fun ω => π (τ ω)) p := by
  classical
  intro ω
  exact (h'.sum_ite fun ω' => π ω' = ω).trans (h ω)

theorem IsPush.cls_comp {π : Ω' → Ω} (h : IsPush p' π p) (X : Ω → α) (ω' : Ω') :
    cls p' (fun ω' => X (π ω')) ω' = cls p X (π ω') :=
  h.sum_ite fun ω => X ω = X (π ω')

theorem IsPush.ent_comp {π : Ω' → Ω} (h : IsPush p' π p) (X : Ω → α) :
    ent p' (fun ω' => X (π ω')) = ent p X := by
  unfold ent
  rw [← h.sum_comp fun ω => -Real.log (cls p X ω)]
  exact Finset.sum_congr rfl fun ω' _ => by rw [h.cls_comp]

theorem IsPush.condEnt_comp {π : Ω' → Ω} (h : IsPush p' π p) (X : Ω → α) (Z : Ω → ζ) :
    condEnt p' (fun ω' => X (π ω')) (fun ω' => Z (π ω')) = condEnt p X Z := by
  unfold condEnt
  rw [h.ent_comp Z, h.ent_comp fun ω => (X ω, Z ω)]

/-! ## Conditionally independent copies -/

open Classical in
theorem sum_pairs (X : Ω → α) (f : Ω → Ω → ℝ) :
    ∑ w : {w : Ω × Ω // X w.1 = X w.2}, f w.1.1 w.1.2 =
      ∑ a, ∑ b, if X a = X b then f a b else 0 := by
  rw [← Fintype.sum_prod_type' fun a b => if X a = X b then f a b else 0, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) fun w : Ω × Ω => f w.1 w.2).symm

/-- Two copies of `Ω` that share the value of `X` and are independent given this value. Both maps to `Ω`
preserve the weights. If `T` determines `X`, then `T` on the first copy and any `U` on the second copy
are independent given `X`. -/
theorem exists_copy (hp : ∀ ω, 0 < p ω) (X : Ω → α) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (p' : Ω' → ℝ) (π₁ π₂ : Ω' → Ω),
      (∀ ω, 0 < p' ω) ∧ IsPush p' π₁ p ∧ IsPush p' π₂ p ∧ (∀ ω, X (π₁ ω) = X (π₂ ω)) ∧
      ∀ {β γ : Type} (T : Ω → β) (U : Ω → γ), Det T X →
        ent p' (fun ω => (T (π₁ ω), U (π₂ ω))) =
          ent p T + ent p (fun ω => (U ω, X ω)) - ent p X := by
  classical
  have hX := cls_pos hp X
  have hinner1 : ∀ a, (∑ b, if X a = X b then p a * p b / cls p X a else 0) = p a := by
    intro a
    have h1 : ∀ b, (if X a = X b then p a * p b / cls p X a else 0) =
        p a / cls p X a * if X b = X a then p b else 0 := by
      intro b
      by_cases h : X a = X b
      · rw [ite_eq_left h, ite_eq_left h.symm]
        ring
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, mul_zero]
    rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.mul_sum]
    have h2 : (∑ b, if X b = X a then p b else 0) = cls p X a :=
      Finset.sum_congr rfl fun b _ => ite_iff _ _ Iff.rfl _ _
    rw [h2]
    exact div_mul_cancel₀ _ (hX a).ne'
  have hinner2 : ∀ b, (∑ a, if X a = X b then p a * p b / cls p X a else 0) = p b := by
    intro b
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (hinner1 b)
    by_cases h : X a = X b
    · rw [ite_eq_left h, ite_eq_left h.symm, cls_eq_of_eq h, mul_comm (p a)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  have hpush1 : IsPush (fun w : {w : Ω × Ω // X w.1 = X w.2} =>
      p w.1.1 * p w.1.2 / cls p X w.1.1) (fun w => w.1.1) p := by
    intro ω
    have h1 := sum_pairs X fun a b => if a = ω then p a * p b / cls p X a else 0
    refine Eq.trans (Eq.trans ?_ h1) ?_
    · exact Finset.sum_congr rfl fun w _ => ite_iff _ _ Iff.rfl _ _
    · have h2 : ∀ a, (∑ b, if X a = X b then
          (if a = ω then p a * p b / cls p X a else 0) else 0) = if a = ω then p a else 0 := by
        intro a
        by_cases h : a = ω
        · simp only [ite_eq_left h]
          exact hinner1 a
        · simp only [ite_eq_right h, ite_self, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl fun a _ => h2 a]
      simp
  have hpush2 : IsPush (fun w : {w : Ω × Ω // X w.1 = X w.2} =>
      p w.1.1 * p w.1.2 / cls p X w.1.1) (fun w => w.1.2) p := by
    intro ω
    have h1 := sum_pairs X fun a b => if b = ω then p a * p b / cls p X a else 0
    refine Eq.trans (Eq.trans ?_ h1) ?_
    · exact Finset.sum_congr rfl fun w _ => ite_iff _ _ Iff.rfl _ _
    · rw [Finset.sum_comm]
      have h2 : ∀ b, (∑ a, if X a = X b then
          (if b = ω then p a * p b / cls p X a else 0) else 0) = if b = ω then p b else 0 := by
        intro b
        by_cases h : b = ω
        · simp only [ite_eq_left h]
          exact hinner2 b
        · simp only [ite_eq_right h, ite_self, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl fun b _ => h2 b]
      simp
  refine ⟨{w : Ω × Ω // X w.1 = X w.2}, inferInstance,
    fun w => p w.1.1 * p w.1.2 / cls p X w.1.1, fun w => w.1.1, fun w => w.1.2,
    fun w => div_pos (mul_pos (hp _) (hp _)) (hX _), hpush1, hpush2, fun w => w.2, ?_⟩
  intro β γ T U hT
  have hU := cls_pos hp fun ω => (U ω, X ω)
  have hTp := cls_pos hp T
  have hcls : ∀ w : {w : Ω × Ω // X w.1 = X w.2},
      cls (fun w : {w : Ω × Ω // X w.1 = X w.2} => p w.1.1 * p w.1.2 / cls p X w.1.1)
        (fun w => (T w.1.1, U w.1.2)) w =
      cls p T w.1.1 * cls p (fun ω => (U ω, X ω)) w.1.2 / cls p X w.1.1 := by
    intro w
    have h1 := sum_pairs X fun a b => if (T a, U b) = (T w.1.1, U w.1.2) then
      p a * p b / cls p X a else 0
    refine Eq.trans (Eq.trans ?_ h1) ?_
    · exact Finset.sum_congr rfl fun w _ => ite_iff _ _ Iff.rfl _ _
    · have h2 : cls p T w.1.1 * cls p (fun ω => (U ω, X ω)) w.1.2 / cls p X w.1.1 =
          ∑ a, ∑ b, (if T a = T w.1.1 then p a else 0) *
            (if (U b, X b) = (U w.1.2, X w.1.2) then p b else 0) / cls p X w.1.1 := by
        have h3 : cls p T w.1.1 = ∑ a, if T a = T w.1.1 then p a else 0 :=
          Finset.sum_congr rfl fun b _ => ite_iff _ _ Iff.rfl _ _
        have h4 : cls p (fun ω => (U ω, X ω)) w.1.2 =
            ∑ b, if (U b, X b) = (U w.1.2, X w.1.2) then p b else 0 :=
          Finset.sum_congr rfl fun b _ => ite_iff _ _ Iff.rfl _ _
        rw [h3, h4, Finset.sum_mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_div]
      rw [h2]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : T a = T w.1.1
      · have hXa := hT _ _ ha
        by_cases hb : (U b, X b) = (U w.1.2, X w.1.2)
        · obtain ⟨hb1, hb2⟩ := Prod.mk.inj hb
          rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (hXa.trans (w.2.trans hb2.symm)),
            ite_eq_left (by rw [ha, hb1]), cls_eq_of_eq hXa]
        · rw [ite_eq_right hb, mul_zero, zero_div]
          by_cases hab : X a = X b
          · rw [ite_eq_left hab, ite_eq_right]
            intro h
            apply hb
            rw [(Prod.mk.inj h).2, ← hab, hXa, w.2]
          · rw [ite_eq_right hab]
      · rw [ite_eq_right ha, zero_mul, zero_div]
        have h5 : ¬(T a, U b) = (T w.1.1, U w.1.2) := fun h => ha (Prod.mk.inj h).1
        rw [ite_eq_right h5, ite_self]
  have hlog : ∀ w : {w : Ω × Ω // X w.1 = X w.2},
      p w.1.1 * p w.1.2 / cls p X w.1.1 *
        -Real.log (cls p T w.1.1 * cls p (fun ω => (U ω, X ω)) w.1.2 / cls p X w.1.1) =
      p w.1.1 * p w.1.2 / cls p X w.1.1 * -Real.log (cls p T w.1.1) +
      p w.1.1 * p w.1.2 / cls p X w.1.1 * -Real.log (cls p (fun ω => (U ω, X ω)) w.1.2) -
      p w.1.1 * p w.1.2 / cls p X w.1.1 * -Real.log (cls p X w.1.1) := by
    intro w
    rw [Real.log_div (mul_pos (hTp _) (hU _)).ne' (hX _).ne',
      Real.log_mul (hTp _).ne' (hU _).ne']
    ring
  have e1 := hpush1.sum_comp fun ω => -Real.log (cls p T ω)
  have e2 := hpush2.sum_comp fun ω => -Real.log (cls p (fun ω => (U ω, X ω)) ω)
  have e3 := hpush1.sum_comp fun ω => -Real.log (cls p X ω)
  have e4 : ∀ (f : {w : Ω × Ω // X w.1 = X w.2} → ℝ) (g : _ → ℝ), (∀ w, f w = g w) →
      ∑ w, f w = ∑ w, g w := fun f g h => Finset.sum_congr rfl fun w _ => h w
  unfold ent
  rw [e4 _ _ fun w => (congrArg (fun x => p w.1.1 * p w.1.2 / cls p X w.1.1 * -Real.log x)
    (hcls w)).trans (hlog w), Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2, e3]

end

end UnimodularTrafficBudgetsForExactRepair
