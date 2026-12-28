/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnimodularTrafficBudgetsForExactRepair.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Superpositions of single-parity layers

This file constructs the superposition of layers on given sets and computes its file size, storage and
traffic.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

variable {n q : ℕ}

/-- In a layer, the symbols of the other nodes of `S` determine the symbol of a node of `S`. -/
theorem layer_repair {S : Finset (Fin n)} {p : Fin n} (hp : p ∈ S) (v w : LayerFile q S p)
    {i : Fin n} (hi : i ∈ S) (h : ∀ j ∈ S, j ≠ i → v.1 j = w.1 j) : v.1 i = w.1 i := by
  by_cases hip : i = p
  · subst hip
    rw [v.2.2, w.2.2]
    exact Finset.sum_congr rfl fun j hj =>
      h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  · have h1 := h p hp (Ne.symm hip)
    have hiS : i ∈ S.erase p := Finset.mem_erase.2 ⟨hip, hi⟩
    rw [v.2.2, w.2.2, ← Finset.add_sum_erase _ _ hiS, ← Finset.add_sum_erase _ _ hiS] at h1
    have h2 : ∑ j ∈ (S.erase p).erase i, v.1 j = ∑ j ∈ (S.erase p).erase i, w.1 j :=
      Finset.sum_congr rfl fun j hj =>
        h j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
    rw [h2] at h1
    exact add_right_cancel h1

/-- A layer file is given by its symbols at the nodes of `S` other than `p`. -/
theorem layer_card [NeZero q] {S : Finset (Fin n)} {p : Fin n} (hp : p ∈ S) :
    Finite (LayerFile q S p) ∧ Nat.card (LayerFile q S p) = q ^ (S.card - 1) := by
  classical
  let e : LayerFile q S p → ({i // i ∈ S.erase p} → ZMod q) := fun v i => v.1 i.1
  have he : Function.Bijective e := by
    constructor
    · intro v w hvw
      have h1 : ∀ i ∈ S.erase p, v.1 i = w.1 i := fun i hi => congrFun hvw ⟨i, hi⟩
      refine Subtype.ext (funext fun i => ?_)
      by_cases hi : i ∈ S.erase p
      · exact h1 i hi
      · by_cases hip : i = p
        · rw [hip, v.2.2, w.2.2]
          exact Finset.sum_congr rfl h1
        · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.2 ⟨hip, h⟩)
          rw [v.2.1 i hiS, w.2.1 i hiS]
    · intro g
      have hmem : ∀ i (hi : i ∈ S.erase p), (if h : i ∈ S.erase p then g ⟨i, h⟩ else
          if i = p then ∑ j, g j else 0) = g ⟨i, hi⟩ := fun i hi => dite_eq_left hi
      refine ⟨⟨fun i => if h : i ∈ S.erase p then g ⟨i, h⟩ else if i = p then ∑ j, g j else 0,
        fun i hi => ?_, ?_⟩, funext fun i => hmem i.1 i.2⟩
      · exact (dite_eq_right fun h => hi (Finset.mem_of_mem_erase h)).trans
          (ite_eq_right fun h => hi (by rw [h]; exact hp))
      · have hpv : (if h : p ∈ S.erase p then g ⟨p, h⟩ else if p = p then ∑ j, g j else 0) =
            ∑ j, g j := (dite_eq_right (Finset.notMem_erase p S)).trans (ite_eq_left rfl)
        refine hpv.trans ?_
        rw [← Finset.sum_coe_sort (S.erase p)]
        exact Finset.sum_congr rfl fun i _ => (hmem i.1 i.2).symm
  refine ⟨Finite.of_injective e he.1, ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective e he), Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_coe, Finset.card_erase_of_mem hp]

/-- For `q ≠ 0`, the superposition of layers on nonempty sets is an exact-repair code. -/
theorem exists_layerSuperposition [NeZero q] {m : ℕ} (S : Fin m → Finset (Fin n))
    (p : Fin m → Fin n) (hp : ∀ k, p k ∈ S k) :
    ∃ C : ExactRepairCode n q, IsLayerSuperposition C S := by
  classical
  let σ : ∀ i : Fin n, Fin (Fintype.card {k : Fin m // i ∈ S k}) ≃ {k : Fin m // i ∈ S k} :=
    fun i => (Fintype.equivFin _).symm
  let τ : ∀ i j : Fin n, Fin (Fintype.card {k : Fin m // i ∈ S k ∧ j ∈ S k}) ≃
      {k : Fin m // i ∈ S k ∧ j ∈ S k} := fun i j => (Fintype.equivFin _).symm
  have hfin : ∀ k, Finite (LayerFile q (S k) (p k)) := fun k => (layer_card (hp k)).1
  have hne : ∀ k, Nonempty (LayerFile q (S k) (p k)) := fun k =>
    ⟨⟨fun _ => 0, fun _ _ => rfl, by simp⟩⟩
  have hcong : ∀ (f : (k : Fin m) → LayerFile q (S k) (p k)) (i : Fin n) (k l : Fin m),
      k = l → (f k).1 i = (f l).1 i := by
    rintro f i k _ rfl
    rfl
  have hw : ∀ (f g : (k : Fin m) → LayerFile q (S k) (p k)) (i : Fin n),
      (fun t => (f (σ i t).1).1 i) = (fun t => (g (σ i t).1).1 i) →
      ∀ k, i ∈ S k → (f k).1 i = (g k).1 i := by
    intro f g i h k hk
    have h1 := congrFun h ((σ i).symm ⟨k, hk⟩)
    have h2 : ((σ i) ((σ i).symm ⟨k, hk⟩)).1 = k := by rw [Equiv.apply_symm_apply]
    exact (hcong f i _ _ h2).symm.trans (h1.trans (hcong g i _ _ h2))
  have hmsg : ∀ (f : (k : Fin m) → LayerFile q (S k) (p k)) (i j : Fin n) (t),
      (fun t => (f (σ i t).1).1 i) ((σ i).symm ⟨(τ i j t).1, (τ i j t).2.1⟩) =
        (f (τ i j t).1).1 i := by
    intro f i j t
    exact hcong f i _ _ (by rw [Equiv.apply_symm_apply])
  let C : ExactRepairCode n q :=
    { File := (k : Fin m) → LayerFile q (S k) (p k)
      finite := inferInstance
      nonempty := inferInstance
      len := fun i => Fintype.card {k : Fin m // i ∈ S k}
      msgLen := fun i j => Fintype.card {k : Fin m // i ∈ S k ∧ j ∈ S k}
      W := fun i f t => (f (σ i t).1).1 i
      S := fun i j w t => w ((σ i).symm ⟨(τ i j t).1, (τ i j t).2.1⟩)
      reconstruct := by
        intro i f g h
        refine funext fun k => Subtype.ext (funext fun j => ?_)
        have h1 : ∀ j ∈ S k, j ≠ i → (f k).1 j = (g k).1 j := fun j hj hji =>
          hw f g j (h j hji) k hj
        by_cases hj : j ∈ S k
        · by_cases hji : j = i
          · rw [hji] at hj ⊢
            exact layer_repair (hp k) _ _ hj h1
          · exact h1 j hj hji
        · rw [(f k).2.1 j hj, (g k).2.1 j hj]
      repair := by
        intro j f g h
        refine funext fun t => ?_
        refine layer_repair (hp _) _ _ (σ j t).2 fun i hi hij => ?_
        have h1 := congrFun (h i hij) ((τ i j).symm ⟨(σ j t).1, hi, (σ j t).2⟩)
        rw [hmsg f i j, hmsg g i j] at h1
        have h2 : ((τ i j) ((τ i j).symm ⟨(σ j t).1, hi, (σ j t).2⟩)).1 = (σ j t).1 := by
          rw [Equiv.apply_symm_apply]
        exact (hcong f i _ _ h2).symm.trans (h1.trans (hcong g i _ _ h2)) }
  exact ⟨C, p, hp, Equiv.refl _, fun i => ⟨σ i, fun f t => rfl⟩,
    fun i j _ => ⟨τ i j, fun f t => hmsg f i j t⟩⟩

/-- The number of ordered pairs of distinct nodes of `S ∩ T`. -/
theorem sum_pairs_layer (S T : Finset (Fin n)) :
    (∑ i ∈ T, ∑ j ∈ T, if i = j then (0 : ℝ) else if i ∈ S ∧ j ∈ S then 1 else 0) =
      ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1) := by
  classical
  have hc : ((S ∩ T).card : ℝ) = ∑ i ∈ T, if i ∈ S then (1 : ℝ) else 0 := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    push_cast
    rfl
  have h1 : ∀ i ∈ T, (∑ j ∈ T, if i = j then (0 : ℝ) else if i ∈ S ∧ j ∈ S then 1 else 0) =
      (if i ∈ S then (1 : ℝ) else 0) * (∑ j ∈ T, if j ∈ S then (1 : ℝ) else 0) -
        if i ∈ S then (1 : ℝ) else 0 := by
    intro i hi
    have h2 : ∀ j ∈ T, (if i = j then (0 : ℝ) else if i ∈ S ∧ j ∈ S then 1 else 0) =
        (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0) -
          if i = j then (if i ∈ S then (1 : ℝ) else 0) else 0 := by
      intro j _
      by_cases hij : i = j
      · subst hij
        by_cases hS : i ∈ S <;> simp [hS]
      · by_cases hS : i ∈ S <;> by_cases hS' : j ∈ S <;> simp [hS, hS', hij]
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      ite_eq_left hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hc]
  ring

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
  classical
  have : NeZero q := ⟨by omega⟩
  choose p₀ hp₀ using hS
  refine ⟨exists_layerSuperposition S p₀ hp₀, ?_⟩
  rintro C ⟨p, hp, e, hW, hM⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  refine ⟨?_, fun i => ?_, fun T => ?_⟩
  · have h1 : Nat.card C.File = ∏ k, q ^ ((S k).card - 1) := by
      rw [Nat.card_congr e, Nat.card_pi]
      exact Finset.prod_congr rfl fun k _ => (layer_card (hp k)).2
    unfold ExactRepairCode.fileSize
    rw [h1, Finset.prod_pow_eq_pow_sum, Nat.cast_pow, Real.logb_pow,
      Real.logb_self_eq_one hq1, mul_one, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_sub (Finset.card_pos.2 ⟨p k, hp k⟩), Nat.cast_one]
  · obtain ⟨σ, -⟩ := hW i
    have h1 := Fintype.card_congr σ
    rwa [Fintype.card_fin, Fintype.card_subtype] at h1
  · have h1 : ∀ i j, (if i = j then (0 : ℝ) else (C.msgLen i j : ℝ)) =
        ∑ k, if i = j then (0 : ℝ) else if i ∈ S k ∧ j ∈ S k then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · simp only [ite_eq_left hij, Finset.sum_const_zero]
      · obtain ⟨τ, -⟩ := hM i j hij
        have h2 := Fintype.card_congr τ
        rw [Fintype.card_fin, Fintype.card_subtype] at h2
        simp only [ite_eq_right hij]
        rw [h2, Finset.card_filter]
        push_cast
        rfl
    unfold ExactRepairCode.traffic
    rw [← Finset.sum_div]
    congr 1
    simp only [h1]
    have h2 : ∀ i ∈ T, (∑ j ∈ T, ∑ k, if i = j then (0 : ℝ) else
        if i ∈ S k ∧ j ∈ S k then 1 else 0) = ∑ k, ∑ j ∈ T, if i = j then (0 : ℝ) else
        if i ∈ S k ∧ j ∈ S k then 1 else 0 := fun i _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => sum_pairs_layer (S k) T

end UnimodularTrafficBudgetsForExactRepair
