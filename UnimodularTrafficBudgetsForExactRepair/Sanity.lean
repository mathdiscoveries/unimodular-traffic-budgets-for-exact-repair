/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnimodularTrafficBudgetsForExactRepair
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Tests of the definitions and witnesses for the hypotheses

Each definition has a test that holds and a test that fails. The witnesses show that the hypotheses of
each theorem of `Challenge.lean` can hold together.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

/-! ## A small code -/

private theorem exists_other (i : Fin 2) : ∃ j : Fin 2, j ≠ i := by
  revert i; decide

/-- Two nodes store the same bit, and each repairs the other by sending it. -/
private def mirror : ExactRepairCode 2 2 where
  File := ZMod 2
  finite := inferInstance
  nonempty := ⟨0⟩
  len := fun _ => 1
  msgLen := fun _ _ => 1
  W := fun _ f _ => f
  S := fun _ _ w => w
  reconstruct := fun i _ _ h => (exists_other i).elim fun j hj => congrFun (h j hj) 0
  repair := fun j _ _ h => (exists_other j).elim fun i hi => h i hi

private theorem fileSize_of_card {C : ExactRepairCode 2 2} (h : Nat.card C.File = 2) :
    C.fileSize = 1 := by
  unfold ExactRepairCode.fileSize
  rw [h]
  exact Real.logb_self_eq_one (by norm_num)

private theorem mirror_card : Nat.card mirror.File = 2 := Nat.card_zmod 2

private theorem traffic_two (C : ExactRepairCode 2 2) :
    C.traffic Finset.univ = ((C.msgLen 0 1 : ℝ) + C.msgLen 1 0) / 2 := by
  unfold ExactRepairCode.traffic
  simp [Fin.sum_univ_two]

private theorem fileSize_of_subsingleton {n q : ℕ} (C : ExactRepairCode n q)
    (h : ∀ f g : C.File, f = g) : C.fileSize = 0 := by
  have : Subsingleton C.File := ⟨h⟩
  obtain ⟨f⟩ := C.nonempty
  unfold ExactRepairCode.fileSize
  rw [Nat.card_of_subsingleton f]
  simp

private theorem fileSize_le_msgLen (C : ExactRepairCode 2 2) (i j : Fin 2) (hij : i ≠ j) :
    C.fileSize ≤ C.msgLen i j := by
  have := C.finite
  have := C.nonempty
  have hinj : Function.Injective fun f : C.File => C.S i j (C.W i f) := by
    intro f g h
    apply C.reconstruct i
    intro k hk
    have hkj : k = j := by omega
    subst hkj
    apply C.repair
    intro l hl
    have hli : l = i := by omega
    subst hli
    exact h
  have hcard : Nat.card C.File ≤ 2 ^ C.msgLen i j := by
    have h := Nat.card_le_card_of_injective _ hinj
    simpa [Nat.card_eq_fintype_card, ZMod.card] using h
  have hpos : (0 : ℝ) < (Nat.card C.File : ℝ) := by exact_mod_cast Nat.card_pos
  have h2 : (Nat.card C.File : ℝ) ≤ (2 : ℝ) ^ C.msgLen i j := by exact_mod_cast hcard
  unfold ExactRepairCode.fileSize
  calc Real.logb ((2 : ℕ) : ℝ) (Nat.card C.File)
      ≤ Real.logb ((2 : ℕ) : ℝ) ((2 : ℝ) ^ C.msgLen i j) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h2
    _ = C.msgLen i j := by
        rw [Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ## Exact-repair codes, file size and traffic -/

/-- Two mirrored nodes form an exact-repair code with file size 1, storage 1 and messages of length 1. -/
theorem exactRepairCode_mirror : ∃ C : ExactRepairCode 2 2,
    Nat.card C.File = 2 ∧ (∀ i, C.len i = 1) ∧ ∀ i j, C.msgLen i j = 1 :=
  ⟨mirror, mirror_card, fun _ => rfl, fun _ _ => rfl⟩

/-- A code with more than one file must send something. -/
theorem not_exactRepairCode_without_messages :
    ¬ ∃ C : ExactRepairCode 2 2, 0 < C.fileSize ∧ ∀ i j, C.msgLen i j = 0 := by
  rintro ⟨C, hpos, h⟩
  have h1 := fileSize_le_msgLen C 0 1 (by decide)
  rw [h] at h1
  norm_num at h1
  linarith

/-- With two files over the binary alphabet the file size is 1. -/
theorem fileSize_eq_one : ∃ C : ExactRepairCode 2 2, Nat.card C.File = 2 ∧ C.fileSize = 1 :=
  ⟨mirror, mirror_card, fileSize_of_card mirror_card⟩

/-- With two files over the binary alphabet the file size is not 2. -/
theorem fileSize_ne_two (C : ExactRepairCode 2 2) (h : Nat.card C.File = 2) : C.fileSize ≠ 2 := by
  rw [fileSize_of_card h]
  norm_num

/-- If all messages between nodes of `T` have length `β`, the traffic is `β |T| (|T| - 1) / 2`. -/
theorem traffic_of_equal_messages {n q : ℕ} (C : ExactRepairCode n q) (T : Finset (Fin n)) (β : ℕ)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → C.msgLen i j = β) :
    C.traffic T = β * ((T.card : ℝ) * (T.card - 1) / 2) := by
  have key : ∀ i ∈ T, (∑ j ∈ T, if i = j then (0 : ℝ) else (C.msgLen i j : ℝ)) =
      (T.card : ℝ) * β - β := by
    intro i hi
    have h1 : ∀ j ∈ T, (if i = j then (0 : ℝ) else (C.msgLen i j : ℝ)) =
        (β : ℝ) - if i = j then (β : ℝ) else 0 := by
      intro j hj
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, h i hi j hj hij]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    simp [hi]
  unfold ExactRepairCode.traffic
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The traffic is 0 in a group with at most one node. -/
theorem traffic_of_card_le_one {n q : ℕ} (C : ExactRepairCode n q) (T : Finset (Fin n))
    (h : T.card ≤ 1) : C.traffic T = 0 := by
  have h0 : (∑ i ∈ T, ∑ j ∈ T, if i = j then (0 : ℝ) else (C.msgLen i j : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    simp [Finset.card_le_one.mp h i hi j hj]
  unfold ExactRepairCode.traffic
  rw [h0]
  norm_num

/-- Two messages of length 1 count once: the traffic of the mirrored nodes is 1. -/
theorem traffic_mirror : ∃ C : ExactRepairCode 2 2,
    (∀ i j, C.msgLen i j = 1) ∧ C.traffic Finset.univ = 1 := by
  refine ⟨mirror, fun _ _ => rfl, ?_⟩
  rw [traffic_two]
  simp [mirror]

/-- The traffic is not the sum of the message lengths over ordered pairs, which would be 2. -/
theorem traffic_ne_two (C : ExactRepairCode 2 2) (h : ∀ i j, C.msgLen i j = 1) :
    C.traffic Finset.univ ≠ 2 := by
  rw [traffic_two, h, h]
  norm_num

/-! ## Achievable budgets and the linear conditions -/

/-- For two nodes, storage 1 at each node and traffic 1 allow the file rate 1. -/
theorem achievable_mirror :
    Achievable 2 ({Finset.univ} : Finset (Finset (Fin 2))) (fun _ => 1) (fun _ => 1) 1 := by
  intro ε hε
  refine ⟨1, one_pos, mirror, ?_, ?_, ?_⟩
  · rw [fileSize_of_card mirror_card]
    norm_num
    linarith
  · intro i
    simp only [mirror]
    norm_num
    linarith
  · intro T hT
    rw [Finset.mem_singleton.mp hT, traffic_two]
    simp only [mirror]
    norm_num
    linarith

/-- Without traffic the file rate 1 is not achievable. -/
theorem not_achievable_without_traffic :
    ¬ Achievable 2 ({Finset.univ} : Finset (Finset (Fin 2))) (fun _ => 1) (fun _ => 0) 1 := by
  intro h
  obtain ⟨N, hN, C, hF, -, hT⟩ := h (1 / 4) (by norm_num)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := hT Finset.univ (Finset.mem_singleton_self _)
  rw [traffic_two] at h1
  have h2 := fileSize_le_msgLen C 0 1 (by decide)
  have h3 := fileSize_le_msgLen C 1 0 (by decide)
  nlinarith

/-- The traffic inequalities hold for `a = (1, 1)`, `R = 1` and traffic budget 1. -/
theorem trafficBound_one :
    TrafficBound ({Finset.univ} : Finset (Finset (Fin 2))) (fun _ => 1) (fun _ => 1) 1 := by
  intro T hT r hr1 hr2
  rw [Finset.mem_singleton.mp hT] at hr2 ⊢
  have hr : r ≤ 2 := by simpa using hr2
  obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
  · norm_num
  · norm_num

/-- The traffic inequalities fail for `a = (1, 1)`, `R = 1` and traffic budget 0. -/
theorem not_trafficBound_zero :
    ¬ TrafficBound ({Finset.univ} : Finset (Finset (Fin 2))) (fun _ => 0) (fun _ => 1) 1 := by
  intro h
  have h1 := h Finset.univ (Finset.mem_singleton_self _) 1 le_rfl (by simp)
  norm_num at h1

/-- The conditions hold for two nodes with storage 1, traffic 1 and file rate 1. -/
theorem conditions_mirror :
    Conditions ({Finset.univ} : Finset (Finset (Fin 2))) (fun _ => 1) (fun _ => 1) 1 :=
  ⟨fun _ => 1, 1, fun _ => ⟨zero_le_one, le_rfl, le_rfl⟩, by norm_num, trafficBound_one⟩

/-- The conditions fail for two nodes with storage 1, traffic 0 and file rate 1. -/
theorem not_conditions_without_traffic :
    ¬ Conditions ({Finset.univ} : Finset (Finset (Fin 2))) (fun _ => 1) (fun _ => 0) 1 := by
  rintro ⟨a, R, -, hF, hT⟩
  have h1 := hT Finset.univ (Finset.mem_singleton_self _) 1 le_rfl (by simp)
  norm_num at h1
  norm_num at hF
  linarith

/-! ## The incidence matrix -/

/-- The entry of a node in the group is 1. -/
theorem incidence_of_mem :
    incidence ({{0}} : Finset (Finset (Fin 2))) ⟨{0}, Finset.mem_singleton_self _⟩ 0 = 1 := by
  simp [incidence]

/-- The entry of a node outside the group is not 1. -/
theorem incidence_of_notMem :
    incidence ({{0}} : Finset (Finset (Fin 2))) ⟨{0}, Finset.mem_singleton_self _⟩ 1 ≠ 1 := by
  simp [incidence]

/-- The family whose only group is the set of all nodes has a totally unimodular incidence matrix. -/
theorem totallyUnimodular_univ (n : ℕ) :
    (incidence ({Finset.univ} : Finset (Finset (Fin n)))).IsTotallyUnimodular := by
  intro k f g hf _
  have hsub : ∀ a b : {T // T ∈ ({Finset.univ} : Finset (Finset (Fin n)))}, a = b := fun a b =>
    Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)
  match k, f, g, hf with
  | 0, f, g, _ => exact ⟨1, by simp⟩
  | 1, f, g, _ =>
    refine ⟨1, ?_⟩
    have h1 : (f 0).1 = Finset.univ := Finset.mem_singleton.mp (f 0).2
    simp [incidence, h1]
  | k + 2, f, g, hf =>
    have h01 : (0 : Fin (k + 2)) = 1 := hf (hsub _ _)
    exact absurd h01 (by simp)

/-- The three pairs of three nodes, with the set of all nodes, have an incidence matrix that is not
totally unimodular: the rows of the pairs have determinant 2. -/
theorem not_totallyUnimodular_triangle :
    ¬ (incidence ({{0, 1}, {1, 2}, {0, 2}, Finset.univ} :
      Finset (Finset (Fin 3)))).IsTotallyUnimodular := by
  intro h
  let f : Fin 3 → {T // T ∈ ({{0, 1}, {1, 2}, {0, 2}, Finset.univ} : Finset (Finset (Fin 3)))} :=
    ![⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{0, 2}, by decide⟩]
  have hf : Function.Injective f := by decide
  obtain ⟨s, hs⟩ := h 3 f id hf Function.injective_id
  have h2 : ((incidence ({{0, 1}, {1, 2}, {0, 2}, Finset.univ} :
      Finset (Finset (Fin 3)))).submatrix f id).det = 2 := by
    rw [Matrix.det_fin_three]
    decide
  rw [h2] at hs
  revert hs
  cases s <;> decide

/-- For the triangle, storage 1/2 at each node, no traffic in the pairs and traffic 1/2 in total satisfy
the conditions with file rate 1/2. -/
theorem conditions_triangle :
    Conditions ({{0, 1}, {1, 2}, {0, 2}, Finset.univ} : Finset (Finset (Fin 3)))
      (fun _ => 1 / 2) (fun T => if T = Finset.univ then 1 / 2 else 0) (1 / 2) := by
  have hall : ∀ T ∈ ({{0, 1}, {1, 2}, {0, 2}, Finset.univ} : Finset (Finset (Fin 3))),
      (T.card = 2 ∧ T ≠ Finset.univ) ∨ (T.card = 3 ∧ T = Finset.univ) := by decide
  refine ⟨fun _ => 1 / 2, 1, fun _ => by norm_num, ?_, ?_⟩
  · simp only [Fin.sum_univ_three]
    norm_num
  intro T hT r hr1 hr2
  simp only [Finset.sum_const, nsmul_eq_mul]
  rcases hall T hT with ⟨hc, hne⟩ | ⟨hc, he⟩
  · rw [hc] at hr2 ⊢
    simp only [hne, ite_false]
    obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
    · norm_num
    · norm_num
  · rw [hc] at hr2 ⊢
    simp only [he, ite_true]
    obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    · norm_num
    · norm_num
    · norm_num

/-! ## Single-parity layers -/

private theorem erase_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide

private theorem parity_two (w : Fin 2 → ZMod 2)
    (h : w 0 = ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 0, w i) : w 0 = w 1 := by
  rwa [erase_zero, Finset.sum_singleton] at h

private theorem parity_one (w : Fin 2 → ZMod 2) (p : Fin 2) (hp : p ∈ ({0} : Finset (Fin 2)))
    (h : w p = ∑ i ∈ ({0} : Finset (Fin 2)).erase p, w i) : w p = 0 := by
  obtain rfl := Finset.mem_singleton.mp hp
  simpa using h

/-- The binary layer on two nodes has two files. -/
theorem layerFile_card : Nat.card (LayerFile 2 (Finset.univ : Finset (Fin 2)) 0) = 2 := by
  change Nat.card {v : Fin 2 → ZMod 2 // (∀ i, i ∉ (Finset.univ : Finset (Fin 2)) → v i = 0) ∧
    v 0 = ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 0, v i} = 2
  rw [Nat.card_eq_fintype_card]
  decide

/-- A node outside the layer has the symbol 0. -/
theorem not_layerFile_outside :
    ¬ ∃ v : LayerFile 2 ({0, 1} : Finset (Fin 3)) 0, v.1 2 ≠ 0 := by
  rintro ⟨v, hv⟩
  exact hv (v.2.1 2 (by decide))

/-- The symbols of a layer on two nodes satisfy the parity relation. -/
theorem not_layerFile_parity :
    ¬ ∃ v : LayerFile 2 (Finset.univ : Finset (Fin 2)) 0, v.1 0 ≠ v.1 1 := by
  rintro ⟨v, hv⟩
  exact hv (parity_two v.1 v.2.2)

/-- The files of the mirrored nodes are the files of one layer on both nodes. -/
private def mirrorEquiv :
    ZMod 2 ≃ ((_ : Fin 1) → LayerFile 2 (Finset.univ : Finset (Fin 2)) 0) where
  toFun f := fun _ => ⟨fun _ => f, fun i hi => absurd (Finset.mem_univ i) hi, by
    rw [erase_zero, Finset.sum_singleton]⟩
  invFun g := (g 0).1 1
  left_inv _ := rfl
  right_inv g := by
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    apply Subtype.ext
    funext i
    have h := parity_two (g 0).1 (g 0).2.2
    fin_cases i
    · exact h.symm
    · rfl

/-- Two mirrored nodes are the single-parity layer on both nodes. -/
theorem isLayerSuperposition_mirror : ∃ C : ExactRepairCode 2 2,
    Nat.card C.File = 2 ∧ IsLayerSuperposition C fun _ : Fin 1 => Finset.univ := by
  refine ⟨mirror, mirror_card, fun _ => 0, fun _ => Finset.mem_univ _, mirrorEquiv, ?_, ?_⟩
  · intro i
    exact ⟨(Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).symm, fun _ _ => rfl⟩
  · intro i j _
    exact ⟨(Equiv.subtypeUnivEquiv fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩).symm,
      fun _ _ => rfl⟩

/-- A layer on one node stores a constant, so its file size is not positive. -/
theorem not_isLayerSuperposition_singleton : ¬ ∃ C : ExactRepairCode 2 2,
    0 < C.fileSize ∧ IsLayerSuperposition C fun _ : Fin 1 => {0} := by
  rintro ⟨C, hpos, p, hp, e, -, -⟩
  have hsub : ∀ f g : C.File, f = g := by
    intro f g
    apply e.injective
    funext k
    apply Subtype.ext
    have hz : ∀ v : LayerFile 2 ({0} : Finset (Fin 2)) (p k), ∀ i, v.1 i = 0 := by
      intro v i
      by_cases hi : i ∈ ({0} : Finset (Fin 2))
      · have hip : i = p k :=
          (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp (hp k)).symm
        rw [hip]
        exact parity_one v.1 (p k) (hp k) v.2.2
      · exact v.2.1 i hi
    funext i
    rw [hz, hz]
  rw [fileSize_of_subsingleton C hsub] at hpos
  exact lt_irrefl _ hpos

/-- A layer on the empty set is not allowed. -/
theorem not_isLayerSuperposition_empty (C : ExactRepairCode 2 2) :
    ¬ IsLayerSuperposition C fun _ : Fin 1 => ∅ := by
  rintro ⟨p, hp, -⟩
  exact absurd (hp 0) (Finset.notMem_empty _)

/-! ## Witnesses for the hypotheses of the theorems -/

/-- Witness for `group_budget_iff_totallyUnimodular`. -/
theorem witness_group_budget_iff_totallyUnimodular :
    ∃ (n : ℕ) (_ : 2 ≤ n) (L : Finset (Finset (Fin n))) (_ : Finset.univ ∈ L), True :=
  ⟨2, le_rfl, {Finset.univ}, Finset.mem_singleton_self _, trivial⟩

/-- Witness for `totallyUnimodular_iff_achievable_iff_conditions`. -/
theorem witness_totallyUnimodular_iff_achievable_iff_conditions :
    ∃ (n : ℕ) (_ : 2 ≤ n) (L : Finset (Finset (Fin n))) (_ : Finset.univ ∈ L), True :=
  ⟨2, le_rfl, {Finset.univ}, Finset.mem_singleton_self _, trivial⟩

/-- Witness for `integral_data_layers`: two nodes with `a = (1, 1)`, `R = 1`, `F = 1` and traffic 1. -/
theorem witness_integral_data_layers :
    ∃ (n : ℕ) (_ : 2 ≤ n) (L : Finset (Finset (Fin n))) (_ : Finset.univ ∈ L)
      (_ : (incidence L).IsTotallyUnimodular) (q : ℕ) (_ : 2 ≤ q) (a : Fin n → ℕ) (R : ℕ) (F : ℕ)
      (B : Finset (Fin n) → ℝ) (_ : ∀ T ∈ L, 0 ≤ B T) (_ : ∀ (i : Fin n), a i ≤ R)
      (_ : F + R = ∑ i : Fin n, a i)
      (_ : TrafficBound L B (fun (i : Fin n) => (a i : ℝ)) (R : ℝ)), True :=
  ⟨2, le_rfl, {Finset.univ}, Finset.mem_singleton_self _, totallyUnimodular_univ 2, 2, le_rfl,
    fun _ => 1, 1, 1, fun _ => 1, fun _ _ => zero_le_one, fun _ => le_rfl, by simp,
    by simpa using trafficBound_one, trivial⟩

/-- Witness for `rational_data_layers`: two nodes with storage 1, traffic 1 and file rate 1. -/
theorem witness_rational_data_layers :
    ∃ (n : ℕ) (_ : 2 ≤ n) (L : Finset (Finset (Fin n))) (_ : Finset.univ ∈ L)
      (_ : (incidence L).IsTotallyUnimodular) (q : ℕ) (_ : 2 ≤ q) (α : Fin n → ℚ)
      (B : Finset (Fin n) → ℚ) (F : ℚ) (_ : ∀ (i : Fin n), 0 ≤ α i) (_ : ∀ T ∈ L, 0 ≤ B T)
      (_ : 0 ≤ F)
      (_ : Conditions L (fun (i : Fin n) => (α i : ℝ)) (fun (T : Finset (Fin n)) => (B T : ℝ))
        (F : ℝ)), True :=
  ⟨2, le_rfl, {Finset.univ}, Finset.mem_singleton_self _, totallyUnimodular_univ 2, 2, le_rfl,
    fun _ => 1, fun _ => 1, 1, fun _ => zero_le_one, fun _ _ => zero_le_one, zero_le_one,
    by simpa using conditions_mirror, trivial⟩

/-- Witness for `exists_rational_not_achievable`: the triangle. -/
theorem witness_exists_rational_not_achievable :
    ∃ (n : ℕ) (_ : 2 ≤ n) (L : Finset (Finset (Fin n))) (_ : Finset.univ ∈ L)
      (_ : ¬(incidence L).IsTotallyUnimodular), True :=
  ⟨3, by norm_num, {{0, 1}, {1, 2}, {0, 2}, Finset.univ}, by decide,
    not_totallyUnimodular_triangle, trivial⟩

/-- Witness for `conditions_of_achievable`: two mirrored nodes. -/
theorem witness_conditions_of_achievable :
    ∃ (n : ℕ) (_ : 2 ≤ n) (L : Finset (Finset (Fin n))) (_ : Finset.univ ∈ L) (q : ℕ) (_ : 2 ≤ q)
      (α : Fin n → ℝ) (B : Finset (Fin n) → ℝ) (F : ℝ) (_ : ∀ (i : Fin n), 0 ≤ α i)
      (_ : ∀ T ∈ L, 0 ≤ B T) (_ : 0 ≤ F) (_ : Achievable q L α B F), True :=
  ⟨2, le_rfl, {Finset.univ}, Finset.mem_singleton_self _, 2, le_rfl, fun _ => 1, fun _ => 1, 1,
    fun _ => zero_le_one, fun _ _ => zero_le_one, zero_le_one, achievable_mirror, trivial⟩

/-- Witness for `layerSuperposition_exists_and_measures`: one layer on two nodes. -/
theorem witness_layerSuperposition_exists_and_measures :
    ∃ (n : ℕ) (q : ℕ) (m : ℕ) (_ : 2 ≤ q) (S : Fin m → Finset (Fin n))
      (_ : ∀ (k : Fin m), (S k).Nonempty), True :=
  ⟨2, 2, 1, le_rfl, fun _ => Finset.univ, fun _ => Finset.univ_nonempty, trivial⟩

end UnimodularTrafficBudgetsForExactRepair
