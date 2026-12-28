/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnimodularTrafficBudgetsForExactRepair.Necessity
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The obstruction when the matrix is not totally unimodular

A square submatrix with determinant outside `{0, 1, -1}` gives a fractional rational vector `x` with
integral sums over the selected groups. The budgets built from `x` satisfy the linear conditions. If
they were achievable, the limiting pair loads would be forced to equal `x i * x j`, and then every
entry of `x` would be `0` or `1`.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

variable {n : ℕ} {L : Finset (Finset (Fin n))}

/-- The sum over a group, written with a submatrix of the incidence matrix that contains the support. -/
theorem sum_eq_submatrix {K : Type*} [Ring K] {k : ℕ} (f : Fin k → {T // T ∈ L})
    (g : Fin k → Fin n) (hg : Function.Injective g) (w : Fin n → K)
    (hw : ∀ i, i ∉ Set.range g → w i = 0) (l : Fin k) :
    ∑ i ∈ (f l).1, w i = ∑ j, (((incidence L).submatrix f g l j : ℤ) : K) * w (g j) := by
  classical
  rw [← Finset.univ_inter (f l).1, ← Finset.sum_ite_mem]
  symm
  refine Fintype.sum_of_injective g hg _ _ (fun i hi => ?_) fun j => ?_
  · rw [hw i hi, ite_self]
  · by_cases h : g j ∈ (f l).1 <;> simp [incidence, h]

/-- If the incidence matrix of `L` is not totally unimodular, there is a nonzero fractional vector with
integral sums over some groups of `L`, determined by its support and these sums. -/
theorem exists_fractional_point (hL : ¬ (incidence L).IsTotallyUnimodular) :
    ∃ (x : Fin n → ℚ) (k : ℕ) (t : Fin k → Finset (Fin n)), (∀ l, t l ∈ L) ∧
      (∀ i, 0 ≤ x i ∧ x i < 1) ∧ x ≠ 0 ∧ (∀ l, ∃ m : ℤ, ∑ i ∈ t l, x i = m) ∧
      ∀ v : Fin n → ℝ, (∀ i, x i = 0 → v i = 0) → (∀ l, ∑ i ∈ t l, v i = 0) → v = 0 := by
  classical
  unfold Matrix.IsTotallyUnimodular at hL
  push Not at hL
  obtain ⟨k, f, g, -, hg, hdet⟩ := hL
  obtain ⟨M, hM⟩ : ∃ M, M = (incidence L).submatrix f g := ⟨_, rfl⟩
  rw [← hM] at hdet
  have hd0 : M.det ≠ 0 := fun h => hdet ⟨0, by simp [h]⟩
  have hd1 : M.det ≠ 1 := fun h => hdet ⟨1, by simp [h]⟩
  have hd2 : M.det ≠ -1 := fun h => hdet ⟨-1, by simp [h]⟩
  obtain ⟨MQ, hMQ⟩ : ∃ MQ : Matrix (Fin k) (Fin k) ℚ, MQ = M.map fun z => (z : ℚ) := ⟨_, rfl⟩
  have hdQ : MQ.det ≠ 0 := by
    rw [hMQ, ← Int.cast_det]
    exact_mod_cast hd0
  have hinv : MQ * MQ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdQ)
  obtain ⟨j₀, l₀, hy⟩ : ∃ j l, ∀ z : ℤ, MQ⁻¹ j l ≠ z := by
    by_contra hcon
    push Not at hcon
    choose N hN using hcon
    have h1 : M * Matrix.of N = 1 := by
      ext i j
      have h2 := congrFun (congrFun hinv i) j
      rw [Matrix.mul_apply] at h2 ⊢
      have h3 : ((∑ l, M i l * Matrix.of N l j : ℤ) : ℚ) = ((1 : Matrix (Fin k) (Fin k) ℤ) i j : ℤ) := by
        push_cast
        have h4 : (((1 : Matrix (Fin k) (Fin k) ℤ) i j : ℤ) : ℚ) = (1 : Matrix (Fin k) (Fin k) ℚ) i j := by
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
        rw [h4, ← h2]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hN l j, hMQ]
        rfl
      exact_mod_cast h3
    have h5 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h5
    exact (Int.eq_one_or_neg_one_of_mul_eq_one h5).elim hd1 hd2
  have hext : ∀ j, Function.extend g (fun j => Int.fract (MQ⁻¹ j l₀)) 0 (g j) =
      Int.fract (MQ⁻¹ j l₀) := fun j => hg.extend_apply _ _ _
  have hext' : ∀ i, i ∉ Set.range g →
      Function.extend g (fun j => Int.fract (MQ⁻¹ j l₀)) 0 i = 0 := fun i hi =>
    Function.extend_apply' _ _ _ hi
  refine ⟨Function.extend g (fun j => Int.fract (MQ⁻¹ j l₀)) 0, k, fun l => (f l).1,
    fun l => (f l).2, fun i => ?_, fun h => ?_, fun l => ?_, fun v hv hvs => ?_⟩
  · by_cases hi : i ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hi
      rw [hext]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · rw [hext' i hi]
      exact ⟨le_rfl, one_pos⟩
  · have h1 := congrFun h (g j₀)
    rw [hext, Pi.zero_apply, Int.fract, sub_eq_zero] at h1
    exact hy _ h1
  · rw [sum_eq_submatrix f g hg _ hext' l, ← hM]
    have h1 := congrFun (congrFun hinv l) l₀
    rw [Matrix.mul_apply] at h1
    refine ⟨(if l = l₀ then 1 else 0) - ∑ j, M l j * ⌊MQ⁻¹ j l₀⌋, ?_⟩
    have h2 : (((if l = l₀ then 1 else 0 : ℤ)) : ℚ) = ∑ j, (M l j : ℚ) * MQ⁻¹ j l₀ := by
      have h3 : ∑ j, (M l j : ℚ) * MQ⁻¹ j l₀ = ∑ j, MQ l j * MQ⁻¹ j l₀ := by
        rw [hMQ]
        rfl
      rw [h3, h1, Matrix.one_apply]
      push_cast
      rfl
    rw [Int.cast_sub, h2]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hext, Int.fract]
    ring
  · have hv0 : ∀ i, i ∉ Set.range g → v i = 0 := fun i hi => hv i (hext' i hi)
    have hdR : (M.map fun z => (z : ℝ)).det ≠ 0 := by
      rw [← Int.cast_det]
      exact_mod_cast hd0
    have h1 : (fun j => v (g j)) = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hdR (funext fun l => ?_)
      have h2 := hvs l
      rw [sum_eq_submatrix f g hg v hv0 l, ← hM] at h2
      exact h2
    funext i
    by_cases hi : i ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun h1 j
    · exact hv0 i hi

/-- The fractional vector has sum greater than `1`. -/
theorem one_lt_sum {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (hx0 : x ≠ 0) {k : ℕ}
    (t : Fin k → Finset (Fin n)) (m : Fin k → ℕ) (hm : ∀ l, ∑ i ∈ t l, x i = m l)
    (hker : ∀ v : Fin n → ℝ, (∀ i, x i = 0 → v i = 0) → (∀ l, ∑ i ∈ t l, v i = 0) → v = 0) :
    1 < ∑ i, x i := by
  classical
  have hle : ∀ T : Finset (Fin n), ∑ i ∈ T, x i ≤ ∑ i, x i := fun T =>
    Finset.sum_le_univ_sum_of_nonneg fun i => (hx i).1
  by_contra hcon
  have hs : ∑ i, x i ≤ 1 := not_lt.1 hcon
  rcases hs.lt_or_eq with hs | hs
  · refine hx0 (hker x (fun _ h => h) fun l => ?_)
    have h1 : (m l : ℝ) < 1 := (hm l).symm.trans_lt ((hle _).trans_lt hs)
    have h2 : m l < 1 := by exact_mod_cast h1
    rw [hm l, Nat.lt_one_iff.1 h2, Nat.cast_zero]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx0
    have hi₀' : x i₀ ≠ 0 := hi₀
    obtain ⟨i₁, hi₁, hne⟩ : ∃ i₁, x i₁ ≠ 0 ∧ i₁ ≠ i₀ := by
      by_contra h
      push Not at h
      have h1 : ∑ i, x i = x i₀ := Finset.sum_eq_single i₀
        (fun i _ hi => by_contra fun h2 => hi (h i h2)) fun h2 => absurd (Finset.mem_univ _) h2
      linarith [(hx i₀).2]
    have hmem : ∀ l, (i₀ ∈ t l ↔ i₁ ∈ t l) := by
      intro l
      have h1 : (m l : ℝ) ≤ 1 := (hm l).symm.trans_le ((hle _).trans hs.le)
      have h2 : m l ≤ 1 := by exact_mod_cast h1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h3 | h3
      · have h4 := hm l
        rw [h3, Nat.cast_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hx i).1] at h4
        exact ⟨fun h => absurd (h4 _ h) hi₀', fun h => absurd (h4 _ h) hi₁⟩
      · have h4 : ∑ i ∈ (t l)ᶜ, x i = 0 := by
          have h5 := Finset.sum_add_sum_compl (t l) x
          rw [hm l, h3, hs, Nat.cast_one] at h5
          linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hx i).1] at h4
        have h6 : ∀ i, x i ≠ 0 → i ∈ t l := fun i hi =>
          by_contra fun h => hi (h4 i (Finset.mem_compl.2 h))
        exact ⟨fun _ => h6 _ hi₁, fun _ => h6 _ hi₀'⟩
    have h1 := hker (fun i => (if i = i₀ then 1 else 0) - if i = i₁ then 1 else 0)
      (fun i hi => by
        have h2 : i ≠ i₀ := fun h => hi₀' (h ▸ hi)
        have h3 : i ≠ i₁ := fun h => hi₁ (h ▸ hi)
        simp [h2, h3]) (fun l => by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases h : i₀ ∈ t l
        · rw [ite_eq_left h, ite_eq_left ((hmem l).1 h), sub_self]
        · rw [ite_eq_right h, ite_eq_right fun h2 => h ((hmem l).2 h2), sub_self])
    have h2 := congrFun h1 i₀
    simp [hne.symm] at h2

/-- The sum of `b i j` over `T × T`. For symmetric `b` with zero diagonal this is twice the sum over
unordered pairs of distinct nodes in `T`. -/
def pairSum (b : Fin n → Fin n → ℝ) (T : Finset (Fin n)) : ℝ := ∑ i ∈ T, ∑ j ∈ T, b i j

theorem pairSum_insert {b : Fin n → Fin n → ℝ} (hsymm : ∀ i j, b i j = b j i)
    (hdiag : ∀ i, b i i = 0) {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    pairSum b (insert i T) = pairSum b T + 2 * ∑ j ∈ T, b i j := by
  classical
  unfold pairSum
  simp only [Finset.sum_insert hi, hdiag, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => hsymm j i]
  ring

theorem pairSum_erase {b : Fin n → Fin n → ℝ} (hsymm : ∀ i j, b i j = b j i)
    (hdiag : ∀ i, b i i = 0) {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    pairSum b T = pairSum b (T.erase i) + 2 * ∑ j ∈ T, b i j := by
  classical
  have h := pairSum_insert hsymm hdiag (Finset.notMem_erase i T)
  rw [Finset.insert_erase hi] at h
  rw [h, ← Finset.add_sum_erase T (fun j => b i j) hi, hdiag, zero_add]

theorem pairSum_univ {b : Fin n → Fin n → ℝ} (hsymm : ∀ i j, b i j = b j i)
    (T : Finset (Fin n)) :
    pairSum b Finset.univ = pairSum b T + pairSum b Tᶜ + 2 * ∑ i ∈ Tᶜ, ∑ j ∈ T, b i j := by
  classical
  unfold pairSum
  have h1 : ∀ i, ∑ j, b i j = ∑ j ∈ T, b i j + ∑ j ∈ Tᶜ, b i j := fun i =>
    (Finset.sum_add_sum_compl T _).symm
  have h2 : ∑ i ∈ T, ∑ j ∈ Tᶜ, b i j = ∑ i ∈ Tᶜ, ∑ j ∈ T, b i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsymm j i
  rw [← Finset.sum_add_sum_compl T]
  simp only [h1, Finset.sum_add_distrib]
  rw [h2]
  ring

/-- The budgets force `R = 1` and `a = x`. -/
theorem forced_storage {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : ∑ i, x i = s)
    (hs1 : 1 < s) {k : ℕ} (t : Fin k → Finset (Fin n)) (m : Fin k → ℕ)
    (hm : ∀ l, ∑ i ∈ t l, x i = m l)
    (hker : ∀ v : Fin n → ℝ, (∀ i, x i = 0 → v i = 0) → (∀ l, ∑ i ∈ t l, v i = 0) → v = 0)
    {f : ℕ} (hf2 : s < f + 1) {a : Fin n → ℝ} {b : Fin n → Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ x i)
    (hBt : ∀ l, pairSum b (t l) / 2 ≤ (m l : ℝ) * (m l - 1) / 2)
    (hBV : pairSum b Finset.univ / 2 ≤ (f : ℝ) * s - (f : ℝ) * (f + 1) / 2)
    (hlow : ∀ T (r : ℕ), (r : ℝ) * ∑ i ∈ T, a i -
      (r : ℝ) * (r + 1) / 2 * (∑ i, a i - (s - 1)) ≤ pairSum b T / 2) :
    a = x := by
  classical
  have hle : ∑ i, a i ≤ s := hs ▸ Finset.sum_le_sum fun i _ => (ha i).2
  suffices hge : s ≤ ∑ i, a i by
    have h1 : ∑ i, (x i - a i) = 0 := by
      rw [Finset.sum_sub_distrib, hs]
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (ha i).2] at h1
    exact funext fun i => (sub_eq_zero.1 (h1 i (Finset.mem_univ i))).symm
  have hf0 : 1 ≤ f := by
    have h1 : (0 : ℝ) < f := by linarith
    exact_mod_cast h1
  rcases hf0.eq_or_lt with hf | hf
  · obtain ⟨R, hR⟩ : ∃ R, R = ∑ i, a i - (s - 1) := ⟨_, rfl⟩
    rw [← hR] at hlow
    rw [← hf, Nat.cast_one] at hf2
    have hrow : ∀ l, ∑ i ∈ t l, a i = R * m l := by
      intro l
      have h1 : (m l : ℝ) < 2 := by
        rw [← hm l]
        have h2 : ∑ i ∈ t l, x i ≤ ∑ i, x i := Finset.sum_le_univ_sum_of_nonneg hx
        linarith
      have h2 : m l < 2 := by exact_mod_cast h1
      have h3 : ∑ i ∈ t l, a i ≤ m l := hm l ▸ Finset.sum_le_sum fun i _ => (ha i).2
      have h4 : 0 ≤ ∑ i ∈ t l, a i := Finset.sum_nonneg fun i _ => (ha i).1
      have h5 : m l = 0 ∨ m l = 1 := by omega
      rcases h5 with h5 | h5
      · rw [h5, Nat.cast_zero] at h3
        rw [h5, Nat.cast_zero, mul_zero]
        exact le_antisymm h3 h4
      · have h6 := hBt l
        have h7 := hlow (t l) 1
        have h8 := hm l
        rw [h5] at h6 h8
        rw [h5]
        push_cast at h6 h7 h8 ⊢
        have h9 : ∑ i ∈ t l, (x i - a i) ≤ ∑ i, (x i - a i) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => sub_nonneg.2 (ha i).2
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h8, hs] at h9
        refine le_antisymm (by linarith) (by linarith)
    have hv := hker (fun i => a i - R * x i) (fun i hi => by
        have h1 := ha i
        rw [hi] at h1
        rw [hi, le_antisymm h1.2 h1.1, mul_zero, sub_zero]) (fun l => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, hm, sub_self])
    have h1 : ∑ i, a i = R * s := by
      rw [← hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => sub_eq_zero.1 (congrFun hv i)
    have h2 : (R - 1) * (s - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
  · have h1 := (hlow Finset.univ f).trans hBV
    have h2 : (2 : ℝ) ≤ f := by exact_mod_cast hf
    have h3 : (f : ℝ) * (f - 1) / 2 * (s - ∑ i, a i) ≤ 0 := by linarith
    have h4 : 0 < (f : ℝ) * (f - 1) / 2 := by
      have : (0 : ℝ) < f - 1 := by linarith
      positivity
    by_contra h5
    exact absurd h3 (not_le.2 (mul_pos h4 (by linarith)))

/-- The loads out of a node into a group with an integral sum are forced. -/
theorem forced_rows {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : ∑ i, x i = s)
    {f : ℕ} (hf2 : s < f + 1) {b : Fin n → Fin n → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hsymm : ∀ i j, b i j = b j i) (hdiag : ∀ i, b i i = 0)
    (hBV : pairSum b Finset.univ / 2 ≤ (f : ℝ) * s - (f : ℝ) * (f + 1) / 2)
    (hlow : ∀ T (r : ℕ), (r : ℝ) * ∑ i ∈ T, x i - (r : ℝ) * (r + 1) / 2 ≤ pairSum b T / 2)
    {T : Finset (Fin n)} {m : ℕ} (hm : ∑ i ∈ T, x i = m)
    (hBT : pairSum b T / 2 ≤ (m : ℝ) * (m - 1) / 2) (i : Fin n) :
    ∑ j ∈ T, b i j = m * x i - if i ∈ T then x i else 0 := by
  classical
  have hpos : ∀ T, 0 ≤ pairSum b T := fun T =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb i j
  have hBT' : pairSum b T / 2 = (m : ℝ) * (m - 1) / 2 := by
    refine le_antisymm hBT ?_
    have h := hlow T m
    rw [hm] at h
    linarith
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi]
    rcases m.eq_zero_or_pos with h0 | h0
    · subst h0
      have h1 : x i = 0 := by
        rw [Nat.cast_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i] at hm
        exact hm i hi
      have h2 := pairSum_erase hsymm hdiag hi
      have h3 := hpos (T.erase i)
      have h4 : 0 ≤ ∑ j ∈ T, b i j := Finset.sum_nonneg fun j _ => hb i j
      rw [Nat.cast_zero] at hBT'
      rw [h1]
      linarith
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      push_cast at hm hBT' ⊢
      have hle : ∀ i ∈ T, ∑ j ∈ T, b i j ≤ p * x i := by
        intro i hi
        have h1 := pairSum_erase hsymm hdiag hi
        have h2 := hlow (T.erase i) p
        have h3 := Finset.add_sum_erase T x hi
        have h4 : ∑ j ∈ T.erase i, x j = p + 1 - x i := by linarith
        rw [h4] at h2
        linarith
      have hsum : ∑ i ∈ T, ∑ j ∈ T, b i j = ∑ i ∈ T, (p : ℝ) * x i := by
        rw [← Finset.mul_sum, hm]
        change pairSum b T = _
        linarith
      rw [(Finset.sum_eq_sum_iff_of_le hle).1 hsum i hi]
      ring
  · rw [ite_eq_right hi, sub_zero]
    have hge : ∀ i ∈ Tᶜ, (m : ℝ) * x i ≤ ∑ j ∈ T, b i j := by
      intro i hi
      have hi' := Finset.mem_compl.1 hi
      have h1 := pairSum_insert hsymm hdiag hi'
      have h2 := hlow (insert i T) m
      rw [Finset.sum_insert hi', hm] at h2
      linarith
    have hc : ∑ i ∈ Tᶜ, x i = s - m := by
      have h := Finset.sum_add_sum_compl T x
      linarith
    have hmf : m ≤ f := by
      have h1 : 0 ≤ ∑ i ∈ Tᶜ, x i := Finset.sum_nonneg fun i _ => hx i
      have h2 : (m : ℝ) < f + 1 := by linarith
      exact Nat.lt_add_one_iff.1 (by exact_mod_cast h2)
    have hsum : ∑ i ∈ Tᶜ, (m : ℝ) * x i = ∑ i ∈ Tᶜ, ∑ j ∈ T, b i j := by
      refine le_antisymm (Finset.sum_le_sum hge) ?_
      have h1 := pairSum_univ hsymm T
      have h2 := hlow Tᶜ (f - m)
      rw [hc, Nat.cast_sub hmf] at h2
      rw [← Finset.mul_sum, hc]
      nlinarith
    exact ((Finset.sum_eq_sum_iff_of_le hge).1 hsum i (Finset.mem_compl.2 hi)).symm

/-- No pair loads meet the budgets of the fractional vector. -/
theorem obstruction {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (hx0 : x ≠ 0) {s : ℝ}
    (hs : ∑ i, x i = s) {k : ℕ} (t : Fin k → Finset (Fin n)) (m : Fin k → ℕ)
    (hm : ∀ l, ∑ i ∈ t l, x i = m l)
    (hker : ∀ v : Fin n → ℝ, (∀ i, x i = 0 → v i = 0) → (∀ l, ∑ i ∈ t l, v i = 0) → v = 0)
    {f : ℕ} (hf2 : s < f + 1) {a : Fin n → ℝ} {b : Fin n → Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ x i)
    (hb : ∀ i j, 0 ≤ b i j) (hsymm : ∀ i j, b i j = b j i) (hdiag : ∀ i, b i i = 0)
    (hBt : ∀ l, pairSum b (t l) / 2 ≤ (m l : ℝ) * (m l - 1) / 2)
    (hBV : pairSum b Finset.univ / 2 ≤ (f : ℝ) * s - (f : ℝ) * (f + 1) / 2)
    (hlow : ∀ T (r : ℕ), (r : ℝ) * ∑ i ∈ T, a i -
      (r : ℝ) * (r + 1) / 2 * (∑ i, a i - (s - 1)) ≤ pairSum b T / 2) : False := by
  classical
  have hs1 : 1 < s := hs ▸ one_lt_sum hx hx0 t m hm hker
  have hax := forced_storage (fun i => (hx i).1) hs hs1 t m hm hker hf2 ha hBt hBV hlow
  subst hax
  have hlow' : ∀ T (r : ℕ), (r : ℝ) * ∑ i ∈ T, a i - (r : ℝ) * (r + 1) / 2 ≤
      pairSum b T / 2 := by
    intro T r
    have h := hlow T r
    rwa [hs, sub_sub_cancel, mul_one] at h
  have hzero : ∀ j, a j = 0 → ∀ i, b i j = 0 := by
    intro j hj i
    have h1 := pairSum_erase hsymm hdiag (Finset.mem_univ j)
    have h2 := hlow' (Finset.univ.erase j) f
    have h3 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
    have h4 : ∑ i ∈ Finset.univ.erase j, a i = s := by linarith
    rw [h4] at h2
    have h5 : ∑ i, b j i ≤ 0 := by linarith
    have h6 := Finset.single_le_sum (f := fun i => b j i) (fun i _ => hb j i) (Finset.mem_univ i)
    rw [hsymm]
    exact le_antisymm (h6.trans h5) (hb j i)
  refine hx0 (funext fun i => ?_)
  have hv := hker (fun j => b i j - a i * a j + if i = j then a i else 0) (fun j hj => by
      by_cases hij : i = j
      · subst hij
        simp [hj, hdiag]
      · simp [hj, hij, hzero j hj i]) (fun l => by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm,
        Finset.sum_ite_eq, forced_rows (fun i => (hx i).1) hs hf2 hb hsymm hdiag hBV hlow'
          (hm l) (hBt l) i]
      ring)
  have h1 := congrFun hv i
  simp only [hdiag, ite_true, Pi.zero_apply] at h1
  have h2 : a i * (1 - a i) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · linarith [(hx i).2]

/-- The least traffic of a unit of weight on layers that meet a group in `y` nodes on average. -/
def phi (y : ℚ) : ℚ := ⌊y⌋ * y - ⌊y⌋ * (⌊y⌋ + 1) / 2

theorem le_phi (y : ℚ) (r : ℤ) : (r : ℚ) * y - r * (r + 1) / 2 ≤ phi y := by
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  unfold phi
  obtain ⟨f, hf⟩ : ∃ f, f = ⌊y⌋ := ⟨_, rfl⟩
  rw [← hf] at h1 h2 ⊢
  rcases lt_trichotomy r f with h | h | h
  · have h3 : (r : ℚ) + 1 ≤ f := by exact_mod_cast h
    nlinarith
  · rw [h]
  · have h3 : (f : ℚ) + 1 ≤ r := by exact_mod_cast h
    nlinarith

theorem phi_nonneg (y : ℚ) : 0 ≤ phi y := by simpa using le_phi y 0

theorem phi_natCast (m : ℕ) : phi m = (m : ℚ) * (m - 1) / 2 := by
  unfold phi
  rw [Int.floor_natCast]
  push_cast
  ring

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
  classical
  obtain ⟨x, k, t, htL, hx, hx0, hint, hker⟩ := exists_fractional_point hL
  have hm' : ∀ l, ∃ m : ℕ, ∑ i ∈ t l, x i = m := by
    intro l
    obtain ⟨z, hz⟩ := hint l
    have h1 : (0 : ℚ) ≤ z := hz ▸ Finset.sum_nonneg fun i _ => (hx i).1
    lift z to ℕ using by exact_mod_cast h1
    exact ⟨z, by exact_mod_cast hz⟩
  choose m hm using hm'
  have hxR : ∀ i, 0 ≤ (x i : ℝ) ∧ (x i : ℝ) < 1 := fun i =>
    ⟨by exact_mod_cast (hx i).1, by exact_mod_cast (hx i).2⟩
  have hx0R : (fun i => (x i : ℝ)) ≠ 0 := by
    intro h
    refine hx0 (funext fun i => ?_)
    have h1 : (x i : ℝ) = 0 := congrFun h i
    exact_mod_cast h1
  have hmR : ∀ l, ∑ i ∈ t l, (x i : ℝ) = m l := fun l => by exact_mod_cast hm l
  have hkerR : ∀ v : Fin n → ℝ, (∀ i, (x i : ℝ) = 0 → v i = 0) →
      (∀ l, ∑ i ∈ t l, v i = 0) → v = 0 := fun v h1 h2 =>
    hker v (fun i hi => h1 i (by rw [hi, Rat.cast_zero])) h2
  have hs1 : 1 < ∑ i, x i := by exact_mod_cast one_lt_sum hxR hx0R t m hmR hkerR
  refine ⟨x, fun T => phi (∑ i ∈ T, x i), ∑ i, x i - 1, fun i => (hx i).1,
    fun T _ => phi_nonneg _, sub_pos.2 hs1, ⟨fun i => (x i : ℝ), 1, fun i => ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨(hxR i).1, le_rfl, (hxR i).2.le⟩
  · push_cast
    rfl
  · intro T _ r _ _
    have h : (((r : ℤ) : ℚ) * (∑ i ∈ T, x i) - ((r : ℤ) : ℚ) * (((r : ℤ) : ℚ) + 1) / 2 : ℚ) ≤
        phi (∑ i ∈ T, x i) := le_phi _ r
    have h1 := (Rat.cast_le (K := ℝ)).2 h
    push_cast at h1
    rw [mul_one]
    exact h1
  · intro q hq hA
    obtain ⟨a, b, ha, hb, hsymm, hdiag, hB, hlow⟩ := limit_of_achievable hn hV hq hA
    obtain ⟨f, hf⟩ : ∃ f : ℕ, ⌊∑ i, x i⌋ = f :=
      Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (by linarith))
    have hf2 := Int.lt_floor_add_one (∑ i, x i)
    rw [hf] at hf2
    refine obstruction hxR hx0R (s := ((∑ i, x i : ℚ) : ℝ)) (by push_cast; rfl) t m hmR hkerR
      (f := f) (by exact_mod_cast hf2) (a := a) (b := b)
      (fun i => ⟨(ha i).1, (ha i).2.1⟩) hb hsymm hdiag (fun l => ?_) ?_ fun T r => ?_
    · refine (hB _ (htL l)).trans (le_of_eq ?_)
      change ((phi (∑ i ∈ t l, x i) : ℚ) : ℝ) = _
      rw [hm l, phi_natCast]
      push_cast
      rfl
    · refine (hB _ hV).trans (le_of_eq ?_)
      change ((phi (∑ i, x i) : ℚ) : ℝ) = _
      unfold phi
      rw [hf]
      push_cast
      rfl
    · have h := hlow T r
      push_cast at h ⊢
      exact h

end UnimodularTrafficBudgetsForExactRepair
