/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnimodularTrafficBudgetsForExactRepair.Entropy
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

/-!
# The ordered repair inequality

This file proves Tian's entropy inequality for ordered repair (arXiv:2611.40189v2, Section 4) with
arbitrary strictly positive weights on a finite sample space and conditioning on a further random
variable `Z`. The proof is an induction on `r` that replaces `Z` by `Z` together with conditionally
independent copies.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

/-- The words of the nodes in `s`. -/
def res {ι Ω : Type} {A : ι → Type} (W : ∀ i, Ω → A i) (s : Finset ι) (ω : Ω) :
    (k : {k // k ∈ s}) → A k.1 :=
  fun k => W k.1 ω

theorem res_eq_iff {ι Ω : Type} {A : ι → Type} {W : ∀ i, Ω → A i} {s : Finset ι} {ω ω' : Ω} :
    res W s ω = res W s ω' ↔ ∀ k ∈ s, W k ω = W k ω' :=
  ⟨fun h k hk => congrFun h ⟨k, hk⟩, fun h => funext fun k => h k.1 k.2⟩

/-- Adding the copies of `U i` for `i ∈ s` to the condition `Z`. -/
theorem exists_extension {ι Ω ζ 𝒲 : Type} [DecidableEq ι] [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 < p ω) {A D : ι → Type} (X : ∀ i, Ω → A i) (U : ∀ i, Ω → D i) (Z : Ω → ζ)
    (V : Ω → 𝒲) (hV : ∀ i, Det V (X i)) (s : Finset ι) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (p' : Ω' → ℝ) (π : Ω' → Ω) (ζ' : Type) (Z' : Ω' → ζ'),
      (∀ ω, 0 < p' ω) ∧ IsPush p' π p ∧ Det Z' (fun ω => Z (π ω)) ∧
      (∀ i ∈ s, ∀ (γ : Type) (g : Ω → γ), Det (X i) g →
        condEnt p' (fun ω => g (π ω)) Z' ≤ condEnt p g fun ω => (U i ω, Z ω)) ∧
      condEnt p V Z - ∑ i ∈ s, (condEnt p (U i) Z - condEnt p (U i) fun ω => (X i ω, Z ω)) ≤
        condEnt p' (fun ω => V (π ω)) Z' := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Ω, inferInstance, p, id, ζ, Z, hp, isPush_id, fun _ _ h => h, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨Ω₁, _, p₁, π, ζ₁, Z₁, hp₁, hπ, hZ₁, hs₁, hE₁⟩ := ih
    obtain ⟨Ω₂, _, p₂, π₁, π₂, hp₂, h1, h2, hX, hind⟩ :=
      exists_copy hp₁ fun ω => (X i (π ω), Z (π ω))
    have h1' : IsPush p₂ (fun ω => π (π₁ ω)) p := hπ.comp h1
    have h2' : IsPush p₂ (fun ω => π (π₂ ω)) p := hπ.comp h2
    refine ⟨Ω₂, inferInstance, p₂, fun ω => π (π₁ ω), ζ₁ × D i,
      fun ω => (Z₁ (π₁ ω), U i (π (π₂ ω))), hp₂, h1',
      fun ω ω' h => hZ₁ _ _ (Prod.mk.inj h).1, ?_, ?_⟩
    · intro j hj γ g hg
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have h3 := condEnt_anti hp₂ (fun ω => g (π (π₁ ω)))
          (Q := fun ω => (Z₁ (π₁ ω), U j (π (π₂ ω))))
          (Z := fun ω => (U j (π (π₂ ω)), Z (π (π₂ ω)))) fun ω ω' h => by
            obtain ⟨ha, hb⟩ := Prod.mk.inj h
            have hc := hZ₁ _ _ ha
            have hd := (Prod.mk.inj (hX ω)).2
            have he := (Prod.mk.inj (hX ω')).2
            exact Prod.ext hb (hd.symm.trans (hc.trans he))
        refine h3.trans (le_of_eq ?_)
        have h4 : (fun ω => g (π (π₁ ω))) = fun ω => g (π (π₂ ω)) :=
          funext fun ω => hg _ _ (Prod.mk.inj (hX ω)).1
        rw [h4]
        exact h2'.condEnt_comp g fun ω => (U j ω, Z ω)
      · refine (condEnt_anti hp₂ _ (Z := fun ω => Z₁ (π₁ ω)) fun ω ω' h =>
          (Prod.mk.inj h).1).trans ?_
        rw [h1.condEnt_comp (fun ω => g (π ω)) Z₁]
        exact hs₁ j hj γ g hg
    · rw [Finset.sum_insert hi]
      have h3 := hind (fun ω => (V (π ω), Z₁ ω)) (fun ω => U i (π ω)) fun ω ω' h =>
        Prod.ext (hV i _ _ (Prod.mk.inj h).1) (hZ₁ _ _ (Prod.mk.inj h).2)
      have h4 : ent p₂ (fun ω => (V (π (π₁ ω)), Z₁ (π₁ ω), U i (π (π₂ ω)))) =
          ent p₂ fun ω => ((V (π (π₁ ω)), Z₁ (π₁ ω)), U i (π (π₂ ω))) :=
        ent_congr fun ω ω' => by simp only [Prod.mk.injEq, and_assoc]
      have h5 := hπ.condEnt_comp (U i) fun ω => (X i ω, Z ω)
      have h6 := condEnt_anti hp₂ (fun ω => U i (π (π₂ ω))) (Q := fun ω => Z₁ (π₁ ω))
        (Z := fun ω => Z (π (π₂ ω))) fun ω ω' h =>
          (Prod.mk.inj (hX ω)).2.symm.trans ((hZ₁ _ _ h).trans (Prod.mk.inj (hX ω')).2)
      rw [h2'.condEnt_comp (U i) Z] at h6
      have h7 : ent p₂ (fun ω => (U i (π (π₂ ω)), Z₁ (π₁ ω))) =
          ent p₂ fun ω => (Z₁ (π₁ ω), U i (π (π₂ ω))) :=
        ent_congr fun ω ω' => by
          simp only [Prod.mk.injEq]
          exact and_comm
      have h8 := h1.ent_comp Z₁
      unfold condEnt at *
      linarith

/-- Telescoping along a finite ordered set. -/
theorem sum_telescope {ι : Type} [LinearOrder ι] (G : Finset ι → ℝ) (s : Finset ι) :
    G s - G ∅ = ∑ j ∈ s, (G (s.filter (j ≤ ·)) - G (s.filter (j < ·))) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hns : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.sum_insert hns]
    have h1 : (insert a s).filter (a ≤ ·) = insert a s :=
      Finset.filter_true_of_mem fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact (ha x hx).le
    have h2 : (insert a s).filter (a < ·) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl a)]
      exact Finset.filter_true_of_mem fun x hx => ha x hx
    have h3 : ∀ j ∈ s, G ((insert a s).filter (j ≤ ·)) - G ((insert a s).filter (j < ·)) =
        G (s.filter (j ≤ ·)) - G (s.filter (j < ·)) := by
      intro j hj
      rw [Finset.filter_insert, ite_eq_right (not_le.mpr (ha j hj)), Finset.filter_insert,
        ite_eq_right (not_lt.mpr (ha j hj).le)]
    rw [h1, h2, Finset.sum_congr rfl h3, ← ih]
    ring

section

variable {ι : Type} [LinearOrder ι] [Fintype ι] {A : ι → Type} {M : ι → ι → Type}

/-- The chain rule: the entropy of all words is the sum of the entropies given the later words. -/
theorem condEnt_chain {Ω ζ : Type} [Fintype Ω] (p : Ω → ℝ) (W : ∀ i, Ω → A i) (Z : Ω → ζ) :
    condEnt p (fun ω i => W i ω) Z =
      ∑ j, condEnt p (W j) fun ω => (res W (Finset.univ.filter (j < ·)) ω, Z ω) := by
  have h := sum_telescope (fun s => ent p fun ω => (res W s ω, Z ω)) Finset.univ
  have h1 : ent p (fun ω => (res W Finset.univ ω, Z ω)) = ent p fun ω => ((fun i => W i ω), Z ω) :=
    ent_congr fun ω ω' => by
      rw [Prod.mk.injEq, Prod.mk.injEq, res_eq_iff, funext_iff]
      exact and_congr_left fun _ => ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩
  have h2 : ent p (fun ω => (res W ∅ ω, Z ω)) = ent p Z :=
    ent_congr fun ω ω' => by
      simp only [Prod.mk.injEq, res_eq_iff, Finset.notMem_empty, false_implies, implies_true,
        true_and]
  simp only [h1, h2] at h
  unfold condEnt
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine ent_congr fun ω ω' => ?_
  simp only [Prod.mk.injEq, res_eq_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨h3 j le_rfl, fun k hk => h3 k hk.le, h4⟩
  · rintro ⟨h3, h4, h5⟩
    refine ⟨fun k hk => ?_, h5⟩
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact h3
    · exact h4 k hk

/-- One failed node: its entropy given the later words is paid for by the earlier messages. -/
theorem condEnt_le_messages {Ω ζ : Type} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω)
    (W : ∀ i, Ω → A i) (S : ∀ i j, Ω → M i j) (Z : Ω → ζ) (hS : ∀ i j, Det (W i) (S i j))
    (j : ι) (hrep : ∀ ω ω', Z ω = Z ω' → (∀ i, i ≠ j → S i j ω = S i j ω') → W j ω = W j ω') :
    condEnt p (W j) (fun ω => (res W (Finset.univ.filter (j < ·)) ω, Z ω)) ≤
      ∑ i ∈ Finset.univ.filter (· < j), (condEnt p (S i j) Z -
        condEnt p (S i j) fun ω => (res W (Finset.univ.filter (i < ·)) ω, Z ω)) := by
  have h := sum_telescope (fun t =>
    ent p (fun ω => (res (fun i => S i j) t ω, res W (Finset.univ.filter (j < ·)) ω, Z ω)) -
    ent p (fun ω => (res (fun i => S i j) t ω, W j ω, res W (Finset.univ.filter (j < ·)) ω, Z ω)))
    (Finset.univ.filter (· < j))
  have h1 : ent p (fun ω => (res (fun i => S i j) (Finset.univ.filter (· < j)) ω,
      res W (Finset.univ.filter (j < ·)) ω, Z ω)) =
      ent p (fun ω => (res (fun i => S i j) (Finset.univ.filter (· < j)) ω, W j ω,
        res W (Finset.univ.filter (j < ·)) ω, Z ω)) := by
    refine ent_congr fun ω ω' => ?_
    simp only [Prod.mk.injEq, res_eq_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h3, h4, h5⟩
      refine ⟨h3, hrep ω ω' h5 fun i hi => ?_, h4, h5⟩
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact h3 i hi
      · exact hS i j _ _ (h4 i hi)
    · rintro ⟨h3, -, h4, h5⟩
      exact ⟨h3, h4, h5⟩
  have h2 : ent p (fun ω => (res (fun i => S i j) ∅ ω, res W (Finset.univ.filter (j < ·)) ω, Z ω)) =
      ent p (fun ω => (res W (Finset.univ.filter (j < ·)) ω, Z ω)) :=
    ent_congr fun ω ω' => by
      simp only [Prod.mk.injEq, res_eq_iff, Finset.notMem_empty, false_implies, implies_true,
        true_and]
  have h3 : ent p (fun ω => (res (fun i => S i j) ∅ ω, W j ω,
      res W (Finset.univ.filter (j < ·)) ω, Z ω)) =
      ent p (fun ω => (W j ω, res W (Finset.univ.filter (j < ·)) ω, Z ω)) :=
    ent_congr fun ω ω' => by
      simp only [Prod.mk.injEq, res_eq_iff, Finset.notMem_empty, false_implies, implies_true,
        true_and]
  simp only [h1, h2, h3] at h
  have h4 : condEnt p (W j) (fun ω => (res W (Finset.univ.filter (j < ·)) ω, Z ω)) =
      ent p (fun ω => (W j ω, res W (Finset.univ.filter (j < ·)) ω, Z ω)) -
      ent p (fun ω => (res W (Finset.univ.filter (j < ·)) ω, Z ω)) := rfl
  rw [h4, show ∀ a b c : ℝ, a - b = c - c - (b - a) from fun a b c => by ring, h]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i < j := (Finset.mem_filter.mp hi).2
  set t := (Finset.univ.filter (· < j)).filter (i < ·) with ht
  have h5 : ∀ {δ : Type} (V : Ω → δ),
      ent p (fun ω => (res (fun i => S i j) ((Finset.univ.filter (· < j)).filter (i ≤ ·)) ω, V ω)) =
      ent p (fun ω => (S i j ω, res (fun i => S i j) t ω, V ω)) := by
    intro δ V
    refine ent_congr fun ω ω' => ?_
    simp only [ht, Prod.mk.injEq, res_eq_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h6, h7⟩
      exact ⟨h6 i ⟨hij, le_rfl⟩, fun k hk => h6 k ⟨hk.1, hk.2.le⟩, h7⟩
    · rintro ⟨h6, h7, h8⟩
      refine ⟨fun k hk => ?_, h8⟩
      rcases eq_or_lt_of_le hk.2 with rfl | hk'
      · exact h6
      · exact h7 k ⟨hk.1, hk'⟩
  have h6 := condEnt_anti hp (S i j)
    (Q := fun ω => (res (fun i => S i j) t ω, res W (Finset.univ.filter (j < ·)) ω, Z ω))
    (Z := Z) fun ω ω' h => (Prod.mk.inj (Prod.mk.inj h).2).2
  have h7 := condEnt_anti hp (S i j)
    (Q := fun ω => (res W (Finset.univ.filter (i < ·)) ω, Z ω))
    (Z := fun ω => (res (fun i => S i j) t ω, W j ω, res W (Finset.univ.filter (j < ·)) ω, Z ω))
    fun ω ω' h => by
      simp only [ht, Prod.mk.injEq, res_eq_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        at h ⊢
      exact ⟨fun k hk => hS k j _ _ (h.1 k hk.2), h.1 j hij, fun k hk => h.1 k (hij.trans hk), h.2⟩
  have h8 := h5 fun ω => (res W (Finset.univ.filter (j < ·)) ω, Z ω)
  have h9 := h5 fun ω => (W j ω, res W (Finset.univ.filter (j < ·)) ω, Z ω)
  unfold condEnt at h6 h7 ⊢
  linarith

/-- **The ordered repair inequality** (Tian). Suppose that the sample space is finite and every weight
`p ω` is strictly positive, that each message is a function of the word of its sender, and that `Z`
and the messages to a node determine the word of this node. Given `Z`, the entropies of the messages
from earlier to later nodes, with `r (r - 1) / 2` times the entropies of the words, are at least
`r (r + 1) / 2` times the joint entropy of the words. -/
theorem ordered_repair (r : ℕ) : ∀ {Ω ζ : Type} [Fintype Ω] {p : Ω → ℝ} (_ : ∀ ω, 0 < p ω)
    (W : ∀ i, Ω → A i) (S : ∀ i j, Ω → M i j) (Z : Ω → ζ) (_ : ∀ i j, Det (W i) (S i j))
    (_ : ∀ j ω ω', Z ω = Z ω' → (∀ i, i ≠ j → S i j ω = S i j ω') → W j ω = W j ω'),
    (r : ℝ) * (r + 1) / 2 * condEnt p (fun ω i => W i ω) Z ≤
      ∑ j, ∑ i ∈ Finset.univ.filter (· < j), condEnt p (S i j) Z +
      (r : ℝ) * (r - 1) / 2 * ∑ i, condEnt p (W i) Z := by
  induction r with
  | zero =>
    intro Ω ζ _ p hp W S Z hS hrep
    have h : 0 ≤ ∑ j, ∑ i ∈ Finset.univ.filter (· < j), condEnt p (S i j) Z :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => condEnt_nonneg hp _ _
    simpa using h
  | succ r ih =>
    intro Ω ζ _ p hp W S Z hS hrep
    obtain ⟨Ω', _, p', π, ζ', Z', hp', hπ, hZ', hX, hE⟩ := exists_extension hp W
      (fun i => res W (Finset.univ.filter (i < ·))) Z (fun ω i => W i ω)
      (fun i ω ω' h => congrFun h i) Finset.univ
    have h1 := ih hp' (fun i ω => W i (π ω)) (fun i j ω => S i j (π ω)) Z'
      (fun i j ω ω' h => hS i j _ _ h) fun j ω ω' h hh => hrep j _ _ (hZ' _ _ h) hh
    have hchain := condEnt_chain p W Z
    have hA : ∑ i, condEnt p' (fun ω => W i (π ω)) Z' ≤ condEnt p (fun ω i => W i ω) Z := by
      rw [hchain]
      exact Finset.sum_le_sum fun i hi => hX i hi _ (W i) fun _ _ h => h
    have hB : ∑ j, ∑ i ∈ Finset.univ.filter (· < j), condEnt p' (fun ω => S i j (π ω)) Z' ≤
        ∑ j, ∑ i ∈ Finset.univ.filter (· < j), condEnt p (S i j) Z -
          condEnt p (fun ω i => W i ω) Z := by
      rw [hchain, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := condEnt_le_messages hp W S Z hS j (hrep j)
      have h3 : ∑ i ∈ Finset.univ.filter (· < j), condEnt p' (fun ω => S i j (π ω)) Z' ≤
          ∑ i ∈ Finset.univ.filter (· < j),
            condEnt p (S i j) fun ω => (res W (Finset.univ.filter (i < ·)) ω, Z ω) :=
        Finset.sum_le_sum fun i _ => hX i (Finset.mem_univ i) _ (S i j) (hS i j)
      rw [Finset.sum_sub_distrib] at h2
      linarith
    have hsym : ∑ i, (condEnt p (res W (Finset.univ.filter (i < ·))) Z -
        condEnt p (res W (Finset.univ.filter (i < ·))) fun ω => (W i ω, Z ω)) =
        ∑ i, condEnt p (W i) Z - condEnt p (fun ω i => W i ω) Z := by
      rw [hchain, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : ent p (fun ω => (res W (Finset.univ.filter (i < ·)) ω, W i ω, Z ω)) =
          ent p (fun ω => (W i ω, res W (Finset.univ.filter (i < ·)) ω, Z ω)) :=
        ent_congr fun ω ω' => by
          simp only [Prod.mk.injEq]
          exact and_left_comm
      unfold condEnt
      linarith
    rw [hsym] at hE
    have hr1 : (0 : ℝ) ≤ (r : ℝ) * (r + 1) / 2 := by positivity
    have hr2 : (0 : ℝ) ≤ (r : ℝ) * (r - 1) / 2 := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left hE hr1
    have h6 := mul_le_mul_of_nonneg_left hA hr2
    push_cast
    nlinarith [h1, h5, h6, hB]

end

end UnimodularTrafficBudgetsForExactRepair
