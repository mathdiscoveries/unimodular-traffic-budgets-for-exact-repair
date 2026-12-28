/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnimodularTrafficBudgetsForExactRepair.Defs
public import UnimodularTrafficBudgetsForExactRepair.OrderedRepair
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences

/-!
# The linear conditions are necessary

For a single code the ordered repair inequality gives a lower bound on the internal traffic of every set
of nodes. A compactness argument carries these bounds to achievable budgets.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

section

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

theorem ent_res_le_sum {ι : Type} [DecidableEq ι] {A : ι → Type} (hp : ∀ ω, 0 < p ω)
    (hs : ∑ ω, p ω = 1) (W : ∀ i, Ω → A i) (s : Finset ι) :
    ent p (res W s) ≤ ∑ i ∈ s, ent p (W i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : ent p (res W ∅) = ent p fun _ => () :=
      ent_congr fun ω ω' => by simp [res_eq_iff]
    rw [h, ent_const hs, Finset.sum_empty]
  | insert a s ha ih =>
    have h1 : ent p (res W (insert a s)) = ent p fun ω => (W a ω, res W s ω) :=
      ent_congr fun ω ω' => by
        rw [Prod.mk.injEq, res_eq_iff, res_eq_iff, Finset.forall_mem_insert]
    have h2 := condEnt_le_ent hp hs (W a) (res W s)
    unfold condEnt at h2
    rw [Finset.sum_insert ha, h1]
    linarith

theorem ent_uniform {α : Type*} [Nonempty Ω] {X : Ω → α} (hX : Function.Injective X) :
    ent (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) X = Real.log (Fintype.card Ω) := by
  classical
  have hK : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : ∀ ω, cls (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) X ω = (Fintype.card Ω : ℝ)⁻¹ := by
    intro ω
    rw [cls_eq_sum]
    simp [hX.eq_iff]
  unfold ent
  simp only [hc, Real.log_inv, neg_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hK, one_mul]

end

section

variable {n q : ℕ} (C : ExactRepairCode n q) [Fintype C.File] {p : C.File → ℝ}

/-- The ordered repair inequality for the nodes of `T`, listed in any order. -/
theorem ordered_repair_code (hn : 0 < n) (hp : ∀ f, 0 < p f) (hs : ∑ f, p f = 1)
    (T : Finset (Fin n)) (r : ℕ)
    {ι : Type} [LinearOrder ι] [Fintype ι] (e : ι ≃ {i // i ∈ T}) :
    (r : ℝ) * (r + 1) / 2 * (ent p (fun f => f) - ∑ i ∈ Tᶜ, ent p (C.W i)) ≤
      (∑ j : ι, ∑ i : ι, if i < j then
        ent p (fun f => C.S (e i).1 (e j).1 (C.W (e i).1 f)) else 0) +
      (r : ℝ) * (r - 1) / 2 * ∑ i ∈ T, ent p (C.W i) := by
  have h := ordered_repair r hp (fun i : ι => C.W (e i).1)
    (fun i j f => C.S (e i).1 (e j).1 (C.W (e i).1 f)) (res C.W Tᶜ)
    (fun i j f g hfg => congrArg (C.S (e i).1 (e j).1) hfg) (by
      intro j f g hZ hM
      refine C.repair (e j).1 f g fun i hi => ?_
      by_cases hiT : i ∈ T
      · obtain ⟨k, hk⟩ := e.surjective ⟨i, hiT⟩
        have hk' : (e k).1 = i := by rw [hk]
        subst hk'
        exact hM k fun hkj => hi (by rw [hkj])
      · rw [res_eq_iff.1 hZ i (Finset.mem_compl.2 hiT)])
  have h1 : ent p (fun f => ((fun i : ι => C.W (e i).1 f), res C.W Tᶜ f)) = ent p fun f => f := by
    refine ent_congr fun f g => ⟨fun hfg => ?_, fun hfg => by rw [hfg]⟩
    obtain ⟨h2, h3⟩ := Prod.mk.inj hfg
    have h4 : ∀ i, C.W i f = C.W i g := by
      intro i
      by_cases hiT : i ∈ T
      · obtain ⟨k, hk⟩ := e.surjective ⟨i, hiT⟩
        have hk' : (e k).1 = i := by rw [hk]
        subst hk'
        exact congrFun h2 k
      · exact res_eq_iff.1 h3 i (Finset.mem_compl.2 hiT)
    exact C.reconstruct ⟨0, hn⟩ f g fun j _ => h4 j
  have h2 := ent_res_le_sum hp hs C.W Tᶜ
  have hr1 : (0 : ℝ) ≤ (r : ℝ) * (r + 1) / 2 := by positivity
  have hr2 : (0 : ℝ) ≤ (r : ℝ) * (r - 1) / 2 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  refine (mul_le_mul_of_nonneg_left ?_ hr1).trans (h.trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left ?_ hr2)))
  · unfold condEnt
    rw [h1]
    linarith
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact condEnt_le_ent hp hs _ _
    · exact le_rfl
  · rw [← Finset.sum_coe_sort T fun i => ent p (C.W i), ← Equiv.sum_comp e]
    exact Finset.sum_le_sum fun i _ => condEnt_le_ent hp hs _ _

/-- The ordered repair inequality averaged over an order of `T` and its reverse, with half the sum of
the message entropies over the ordered pairs of distinct nodes of `T`. -/
theorem subset_repair_code (hn : 0 < n) (hp : ∀ f, 0 < p f) (hs : ∑ f, p f = 1)
    (T : Finset (Fin n)) (r : ℕ) :
    (r : ℝ) * (r + 1) / 2 * (ent p (fun f => f) - ∑ i ∈ Tᶜ, ent p (C.W i)) ≤
      (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else ent p (fun f => C.S i j (C.W i f))) / 2 +
      (r : ℝ) * (r - 1) / 2 * ∑ i ∈ T, ent p (C.W i) := by
  have h1 := ordered_repair_code C hn hp hs T r (Equiv.refl {i // i ∈ T})
  have h2 := ordered_repair_code C hn hp hs T r (OrderDual.ofDual (α := {i // i ∈ T}))
  have h3 : (∑ j : {i // i ∈ T}ᵒᵈ, ∑ i : {i // i ∈ T}ᵒᵈ, if i < j then
      ent p (fun f => C.S (OrderDual.ofDual i).1 (OrderDual.ofDual j).1
        (C.W (OrderDual.ofDual i).1 f)) else 0) =
      ∑ j : {i // i ∈ T}, ∑ i : {i // i ∈ T}, if j < i then
        ent p (fun f => C.S i.1 j.1 (C.W i.1 f)) else 0 := by
    refine Fintype.sum_equiv OrderDual.ofDual _ _ fun j => ?_
    refine Fintype.sum_equiv OrderDual.ofDual _ _ fun i => ?_
    exact ite_iff _ _ OrderDual.ofDual_lt_ofDual.symm _ _
  have h4 : (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else ent p (fun f => C.S i j (C.W i f))) =
      (∑ j : {i // i ∈ T}, ∑ i : {i // i ∈ T}, if i < j then
        ent p (fun f => C.S i.1 j.1 (C.W i.1 f)) else 0) +
      ∑ j : {i // i ∈ T}, ∑ i : {i // i ∈ T}, if j < i then
        ent p (fun f => C.S i.1 j.1 (C.W i.1 f)) else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_coe_sort T, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_coe_sort T, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right fun h' => h.ne (Subtype.ext h'),
        add_zero]
    · rw [ite_eq_right h.not_lt, ite_eq_right h.not_gt, ite_eq_left (by rw [h]), add_zero]
    · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right fun h' => h.ne (Subtype.ext h').symm,
        zero_add]
  rw [h3] at h2
  rw [h4]
  simp only [Equiv.refl_apply] at h1
  linarith

end

/-- The entropies of a code, in base `q`: `h i` for the word of node `i` and `m i j` for the message
from `i` to `j`. -/
theorem code_bounds {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (C : ExactRepairCode n q) :
    ∃ (h : Fin n → ℝ) (m : Fin n → Fin n → ℝ), (∀ i, 0 ≤ h i ∧ h i ≤ C.len i) ∧
      (∀ i j, 0 ≤ m i j ∧ m i j ≤ C.msgLen i j) ∧ (∀ i, h i ≤ ∑ j, h j - C.fileSize) ∧
      ∀ (T : Finset (Fin n)) (r : ℕ),
        (r : ℝ) * ∑ i ∈ T, h i - (r : ℝ) * (r + 1) / 2 * (∑ i, h i - C.fileSize) ≤
          (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else m i j) / 2 := by
  classical
  have := C.finite
  have := C.nonempty
  have : NeZero q := ⟨by omega⟩
  let _ : Fintype C.File := Fintype.ofFinite _
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  set p : C.File → ℝ := fun _ => (Fintype.card C.File : ℝ)⁻¹ with hpdef
  have hK : (0 : ℝ) < Fintype.card C.File := by exact_mod_cast Fintype.card_pos
  have hp : ∀ f, 0 < p f := fun _ => inv_pos.2 hK
  have hs : ∑ f, p f = 1 := by
    simp only [hpdef, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hK.ne'
  have hid : ent p (fun f => f) = C.fileSize * Real.log q := by
    rw [ent_uniform fun _ _ h => h]
    unfold ExactRepairCode.fileSize Real.logb
    rw [Nat.card_eq_fintype_card, div_mul_cancel₀ _ hlq.ne']
  have hword : ∀ (l : ℕ) (X : C.File → (Fin l → ZMod q)), ent p X / Real.log q ≤ l := by
    intro l X
    rw [div_le_iff₀ hlq]
    refine (ent_le_log_card hp hs X).trans_eq ?_
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hrest : ∀ i, ent p (C.W i) ≤ ∑ j, ent p (C.W j) - C.fileSize * Real.log q := by
    intro i
    have h1 := ent_res_le_sum hp hs C.W (Finset.univ.erase i)
    have h2 : ent p (res C.W (Finset.univ.erase i)) = ent p fun f => f :=
      ent_congr fun f g => ⟨fun hfg => C.reconstruct i f g fun j hj =>
        res_eq_iff.1 hfg j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩), fun hfg => by rw [hfg]⟩
    have h3 := Finset.add_sum_erase Finset.univ (fun j => ent p (C.W j)) (Finset.mem_univ i)
    rw [h2, hid] at h1
    linarith
  refine ⟨fun i => ent p (C.W i) / Real.log q,
    fun i j => ent p (fun f => C.S i j (C.W i f)) / Real.log q,
    fun i => ⟨div_nonneg (ent_nonneg hp hs _) hlq.le, hword _ _⟩,
    fun i j => ⟨div_nonneg (ent_nonneg hp hs _) hlq.le, hword _ _⟩, fun i => ?_, fun T r => ?_⟩
  · have h1 := div_le_div_of_nonneg_right (hrest i) hlq.le
    rw [sub_div, mul_div_cancel_right₀ _ hlq.ne', Finset.sum_div] at h1
    exact h1
  · have h1 := subset_repair_code C (by omega) hp hs T r
    have h2 := Finset.sum_add_sum_compl T fun i => ent p (C.W i)
    rw [hid] at h1
    have h3 : (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else
        ent p (fun f => C.S i j (C.W i f)) / Real.log q) =
        (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else ent p (fun f => C.S i j (C.W i f))) /
          Real.log q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [zero_div]
      · rfl
    rw [h3, ← Finset.sum_div, ← Finset.sum_div, ← h2]
    refine le_of_mul_le_mul_right ?_ hlq
    have h4 : ∀ x : ℝ, x / Real.log q * Real.log q = x := fun x => div_mul_cancel₀ _ hlq.ne'
    have e1 : (r * ((∑ i ∈ T, ent p (C.W i)) / Real.log q) - (r : ℝ) * (r + 1) / 2 *
        ((∑ i ∈ T, ent p (C.W i) + ∑ i ∈ Tᶜ, ent p (C.W i)) / Real.log q - C.fileSize)) *
        Real.log q = r * ∑ i ∈ T, ent p (C.W i) - (r : ℝ) * (r + 1) / 2 *
        (∑ i ∈ T, ent p (C.W i) + ∑ i ∈ Tᶜ, ent p (C.W i) - C.fileSize * Real.log q) := by
      field_simp
    rw [e1, div_right_comm, h4]
    linarith

/-- The numbers that remain in the limit: `a i` for the storage and `b i j` for the traffic. -/
theorem limit_of_achievable {n : ℕ} (hn : 2 ≤ n) {L : Finset (Finset (Fin n))}
    (hV : Finset.univ ∈ L) {q : ℕ} (hq : 2 ≤ q) {α : Fin n → ℝ} {B : Finset (Fin n) → ℝ} {F : ℝ}
    (hA : Achievable q L α B F) :
    ∃ (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ),
      (∀ i, 0 ≤ a i ∧ a i ≤ α i ∧ a i ≤ ∑ j, a j - F) ∧
      (∀ i j, 0 ≤ b i j) ∧ (∀ i j, b i j = b j i) ∧ (∀ i, b i i = 0) ∧
      (∀ T ∈ L, (∑ i ∈ T, ∑ j ∈ T, b i j) / 2 ≤ B T) ∧
      ∀ (T : Finset (Fin n)) (r : ℕ),
        (r : ℝ) * ∑ i ∈ T, a i - (r : ℝ) * (r + 1) / 2 * (∑ i, a i - F) ≤
          (∑ i ∈ T, ∑ j ∈ T, b i j) / 2 := by
  classical
  have hstep : ∀ k : ℕ, ∃ x : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ,
      (∀ i, 0 ≤ x.1 i ∧ x.1 i ≤ α i + 1 / ((k : ℝ) + 1) ∧ x.1 i ≤ ∑ j, x.1 j - x.2.2) ∧
      (∀ i j, 0 ≤ x.2.1 i j) ∧ (∀ i j, x.2.1 i j = x.2.1 j i) ∧ (∀ i, x.2.1 i i = 0) ∧
      F - 1 / ((k : ℝ) + 1) ≤ x.2.2 ∧
      (∀ T ∈ L, (∑ i ∈ T, ∑ j ∈ T, x.2.1 i j) / 2 ≤ B T + 1 / ((k : ℝ) + 1)) ∧
      ∀ (T : Finset (Fin n)) (r : ℕ),
        (r : ℝ) * ∑ i ∈ T, x.1 i - (r : ℝ) * (r + 1) / 2 * (∑ i, x.1 i - x.2.2) ≤
          (∑ i ∈ T, ∑ j ∈ T, x.2.1 i j) / 2 := by
    intro k
    obtain ⟨N, hN, C, hC1, hC2, hC3⟩ := hA (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨h, m, hh, hm, hR, hT⟩ := code_bounds hn hq C
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hsum : ∀ T : Finset (Fin n), (∑ i ∈ T, ∑ j ∈ T,
        (if i = j then 0 else (m i j + m j i) / 2) / (N : ℝ)) =
        (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else m i j) / N := by
      intro T
      have e1 : (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else m j i) =
          ∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else m i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          ite_iff _ _ eq_comm _ _
      have e2 : (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else m i j) =
          ∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else (m i j + m j i) / 2 := by
        have e3 : (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else (m i j + m j i) / 2) =
            ((∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else m i j) +
              ∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else m j i) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · norm_num
          · rfl
        rw [e3, e1]
        ring
      rw [e2]
      simp only [Finset.sum_div]
    have hsd : ∀ T : Finset (Fin n), ∑ i ∈ T, h i / (N : ℝ) = (∑ i ∈ T, h i) / N :=
      fun T => (Finset.sum_div ..).symm
    refine ⟨⟨fun i => h i / N, fun i j => (if i = j then 0 else (m i j + m j i) / 2) / N,
      C.fileSize / N⟩, fun i => ⟨div_nonneg (hh i).1 hN'.le, ?_, ?_⟩, fun i j => ?_, fun i j => ?_,
      fun i => ?_, ?_, fun T hTL => ?_, fun T r => ?_⟩
    · rw [div_le_iff₀ hN']
      linarith [(hh i).2, hC2 i]
    · dsimp only
      rw [hsd, ← sub_div]
      exact div_le_div_of_nonneg_right (hR i) hN'.le
    · refine div_nonneg ?_ hN'.le
      split_ifs
      · exact le_rfl
      · linarith [(hm i j).1, (hm j i).1]
    · dsimp only
      rw [ite_iff _ (inferInstanceAs (Decidable (j = i))) eq_comm, add_comm]
    · dsimp only
      rw [ite_eq_left rfl, zero_div]
    · dsimp only
      rw [le_div_iff₀ hN']
      linarith
    · dsimp only
      rw [hsum, div_right_comm, div_le_iff₀ hN']
      have h1 : (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else m i j) / 2 ≤ C.traffic T := by
        unfold ExactRepairCode.traffic
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
          fun j _ => ?_) (by norm_num)
        split_ifs
        · exact le_rfl
        · exact (hm i j).2
      linarith [hC3 T hTL]
    · dsimp only
      rw [hsum, hsd, hsd, div_right_comm, le_div_iff₀ hN']
      refine le_trans (le_of_eq ?_) (hT T r)
      field_simp
  choose u hu1 hu2 hu3 hu4 hu5 hu6 hu7 using hstep
  have hk1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbox : ∀ k, u k ∈ Set.Icc
      ((fun _ => 0, fun _ _ => 0, F - 1) : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ)
      (fun i => α i + 1, fun _ _ => 2 * (B Finset.univ + 1), ∑ i, (α i + 1)) := by
    intro k
    have ha : ∀ i, (u k).1 i ≤ α i + 1 := fun i => (hu1 k i).2.1.trans (by linarith [hk1 k])
    refine ⟨⟨fun i => (hu1 k i).1, fun i j => hu2 k i j, ?_⟩, ⟨ha, fun i j => ?_, ?_⟩⟩
    · exact le_trans (by linarith [hk1 k]) (hu5 k)
    · have h1 : (u k).2.1 i j ≤ ∑ j', (u k).2.1 i j' :=
        Finset.single_le_sum (fun j' _ => hu2 k i j') (Finset.mem_univ j)
      have h2 : ∑ j', (u k).2.1 i j' ≤ ∑ i', ∑ j', (u k).2.1 i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j', (u k).2.1 i' j')
          (fun i' _ => Finset.sum_nonneg fun j' _ => hu2 k i' j') (Finset.mem_univ i)
      have h3 := hu6 k _ hV
      have h4 := hk1 k
      change (u k).2.1 i j ≤ 2 * (B Finset.univ + 1)
      linarith
    · have h1 := hu1 k ⟨0, by omega⟩
      have h2 : ∑ i, (u k).1 i ≤ ∑ i, (α i + 1) := Finset.sum_le_sum fun i _ => ha i
      change (u k).2.2 ≤ _
      linarith [h1.1, h1.2.2]
  obtain ⟨x, -, φ, hφ, hx⟩ := isCompact_Icc.tendsto_subseq hbox
  have hlim : ∀ (f : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ → ℝ) (c : ℝ), Continuous f →
      (∀ k : ℕ, f (u k) ≤ c + 1 / ((k : ℝ) + 1)) → f x ≤ c := by
    intro f c hf hfu
    have h1 := (hf.tendsto x).comp hx
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h3 := h2.const_add c
    rw [add_zero] at h3
    exact le_of_tendsto_of_tendsto' h1 h3 fun k => hfu (φ k)
  have hlim0 : ∀ (f : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ → ℝ), Continuous f →
      (∀ k : ℕ, f (u k) ≤ 0) → f x ≤ 0 := fun f hf hfu =>
    hlim f 0 hf fun k => (hfu k).trans (by positivity)
  have hG : F ≤ x.2.2 := by
    have := hlim (fun x => F - x.2.2) 0 (by fun_prop) fun k => by
      have := hu5 k
      linarith
    linarith
  refine ⟨x.1, x.2.1, fun i => ⟨?_, ?_, ?_⟩, fun i j => ?_, fun i j => ?_, fun i => ?_,
    fun T hT => ?_, fun T r => ?_⟩
  · have := hlim0 (fun x => -x.1 i) (by fun_prop) fun k => by
      have := (hu1 k i).1
      linarith
    linarith
  · exact hlim (fun x => x.1 i) _ (by fun_prop) fun k => (hu1 k i).2.1
  · have := hlim0 (fun x => x.1 i - (∑ j, x.1 j - x.2.2)) (by fun_prop) fun k => by
      have := (hu1 k i).2.2
      linarith
    linarith
  · have := hlim0 (fun x => -x.2.1 i j) (by fun_prop) fun k => by
      have := hu2 k i j
      linarith
    linarith
  · have h1 := hlim0 (fun x => x.2.1 i j - x.2.1 j i) (by fun_prop) fun k => by
      rw [hu3 k i j, sub_self]
    have h2 := hlim0 (fun x => x.2.1 j i - x.2.1 i j) (by fun_prop) fun k => by
      rw [hu3 k i j, sub_self]
    linarith
  · have h1 := hlim0 (fun x => x.2.1 i i) (by fun_prop) fun k => (hu4 k i).le
    have h2 := hlim0 (fun x => -x.2.1 i i) (by fun_prop) fun k => by
      rw [hu4 k i, neg_zero]
    linarith
  · exact hlim (fun x => (∑ i ∈ T, ∑ j ∈ T, x.2.1 i j) / 2) _ (by fun_prop) fun k => hu6 k T hT
  · have h1 := hlim0 (fun x => (r : ℝ) * ∑ i ∈ T, x.1 i -
      (r : ℝ) * (r + 1) / 2 * (∑ i, x.1 i - x.2.2) - (∑ i ∈ T, ∑ j ∈ T, x.2.1 i j) / 2)
      (by fun_prop) fun k => by
        have := hu7 k T r
        linarith
    have h2 : (0 : ℝ) ≤ (r : ℝ) * (r + 1) / 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_left hG (∑ i, x.1 i)) h2
    linarith

/-- **The conditions are necessary for every family.** Let `n ≥ 2` and `q ≥ 2`. For every family `L`
that contains the group of all nodes, with a totally unimodular incidence matrix or not, nonnegative
`q`-achievable budgets satisfy the linear conditions. -/
theorem conditions_of_achievable (n : ℕ) (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hV : Finset.univ ∈ L) (q : ℕ) (hq : 2 ≤ q)
    (α : Fin n → ℝ) (B : Finset (Fin n) → ℝ) (F : ℝ)
    (hα : ∀ i, 0 ≤ α i) (hB : ∀ T ∈ L, 0 ≤ B T) (hF : 0 ≤ F)
    (h : Achievable q L α B F) : Conditions L α B F := by
  obtain ⟨a, b, h1, -, -, -, h5, h6⟩ := limit_of_achievable hn hV hq h
  exact ⟨a, ∑ i, a i - F, h1, by ring, fun T hT r _ _ => (h6 T r).trans (h5 T hT)⟩

end UnimodularTrafficBudgetsForExactRepair
