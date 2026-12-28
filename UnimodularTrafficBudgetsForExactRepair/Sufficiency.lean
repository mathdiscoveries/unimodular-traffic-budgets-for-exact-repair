/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnimodularTrafficBudgetsForExactRepair.Layers
public import UnimodularTrafficBudgetsForExactRepair.Rounding
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Total unimodularity suffices

All data are nonnegative and satisfy the linear conditions. Integral data are met by peeling the
storage vector into 0-1 vectors. Rational data are first replaced by integral data after
multiplication by a suitable integer. Real data are rounded for every large block length.
-/

@[expose] public section

namespace UnimodularTrafficBudgetsForExactRepair

variable {n : ℕ} {L : Finset (Finset (Fin n))}

/-- Integer division, also for the divisor `0` if the dividend is then `0`. -/
theorem div_bounds (A : ℤ) (R : ℕ) (h : R = 0 → A = 0) :
    (R : ℤ) * (A / R) ≤ A ∧ A ≤ R * (A / R + 1) := by
  rcases R.eq_zero_or_pos with h0 | h0
  · simp [h0, h h0]
  · have h1 : (0 : ℤ) < R := by exact_mod_cast h0
    have h2 := Int.mul_ediv_add_emod A R
    have h3 := Int.emod_nonneg A h1.ne'
    have h4 := Int.emod_lt_of_pos A h1
    constructor
    · linarith
    · rw [mul_add, mul_one]
      linarith

/-- Double counting of the pairs `(i, k)` with `i ∈ S k ∩ T`. -/
theorem sum_card_inter {m : ℕ} (S : Fin m → Finset (Fin n)) (a : Fin n → ℤ)
    (hS : ∀ i, a i = ∑ k, if i ∈ S k then 1 else 0) (T : Finset (Fin n)) :
    ∑ k, ((S k ∩ T).card : ℤ) = ∑ i ∈ T, a i := by
  simp only [hS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  push_cast
  rfl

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
  classical
  let A : Finset (Fin n) → ℤ := fun T => ∑ i ∈ T, (a i : ℤ)
  have hA0 : ∀ T, 0 ≤ A T := fun T => Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  have hAR : ∀ T, A T ≤ T.card * R := fun T => by
    have h := Finset.sum_le_card_nsmul T (fun i => (a i : ℤ)) R
      fun i _ => by exact_mod_cast haR i
    simpa using h
  have hdiv : ∀ T, (R : ℤ) * (A T / R) ≤ A T ∧ A T ≤ R * (A T / R + 1) := fun T =>
    div_bounds _ _ fun h => le_antisymm (by simpa [h] using hAR T) (hA0 T)
  obtain ⟨S, hS, hST⟩ := exists_balanced_sets hL (fun T => A T / R) R (fun i => (a i : ℤ))
    (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast haR i⟩) fun T _ => hdiv T
  have hAu : A Finset.univ = F + R := by
    have h : ((F + R : ℕ) : ℤ) = ((∑ i, a i : ℕ) : ℤ) := by rw [hF]
    push_cast at h
    exact h.symm
  have hne : ∀ k, (S k).Nonempty := by
    intro k
    have hR : (0 : ℤ) < R := by exact_mod_cast (Nat.zero_le _).trans_lt k.2
    have h1 := (hST k _ hV).1
    have h2 : 1 ≤ A Finset.univ / R := Int.le_ediv_of_mul_le hR (by rw [hAu]; linarith)
    rw [Finset.inter_univ] at h1
    exact Finset.card_pos.1 (by exact_mod_cast lt_of_lt_of_le one_pos (h2.trans h1))
  obtain ⟨⟨C, hC⟩, hmeas⟩ := layerSuperposition_exists_and_measures n q R hq S hne
  obtain ⟨h1, h2, h3⟩ := hmeas C hC
  have hsum : ∀ T, ∑ k, ((S k ∩ T).card : ℝ) = ∑ i ∈ T, (a i : ℝ) := fun T => by
    exact_mod_cast sum_card_inter S (fun i => (a i : ℤ)) hS T
  refine ⟨S, C, hC, ?_, fun i => ?_, fun T hTL => ?_⟩
  · have h4 := hsum Finset.univ
    simp only [Finset.inter_univ] at h4
    have h5 : ((F + R : ℕ) : ℝ) = ((∑ i, a i : ℕ) : ℝ) := by rw [hF]
    push_cast at h5
    rw [h1, Finset.sum_sub_distrib, h4, ← h5]
    simp
  · rw [h2, Finset.card_filter]
    exact_mod_cast (hS i).symm
  · rw [h3]
    rcases R.eq_zero_or_pos with hR | hR
    · subst hR
      simpa using hB T hTL
    have hR' : (0 : ℤ) < R := by exact_mod_cast hR
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (hA0 T) hR'.le)
    have hc : ∀ k, (S k ∩ T).card = r ∨ (S k ∩ T).card = r + 1 := by
      intro k
      have h := hST k T hTL
      simp only [hr] at h
      omega
    have hφ : ∀ k, ((S k ∩ T).card : ℝ) * (((S k ∩ T).card : ℝ) - 1) / 2 =
        r * ((S k ∩ T).card : ℝ) - (r : ℝ) * (r + 1) / 2 := by
      intro k
      rcases hc k with h | h <;> rw [h] <;> push_cast <;> ring
    simp only [hφ]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases r.eq_zero_or_pos with h0 | h0
    · subst h0
      simpa using hB T hTL
    · have hrT : r ≤ T.card := by
        have h4 : (R : ℤ) * r ≤ R * T.card := by
          have h5 := (hdiv T).1
          rw [hr] at h5
          exact h5.trans ((hAR T).trans_eq (mul_comm _ _))
        exact_mod_cast le_of_mul_le_mul_left h4 hR'
      have h6 := hT T hTL r h0 hrT
      linarith

/-- Finitely many rational numbers have a common denominator. -/
theorem exists_common_den (s : Finset ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ s, ∃ z : ℤ, (D : ℚ) * x = z := by
  refine ⟨∏ x ∈ s, x.den, Finset.prod_pos fun x _ => x.den_pos, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : ℚ => x.den) hx
  refine ⟨c * x.num, ?_⟩
  rw [hc]
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

/-- Simultaneous approximation: some positive multiple of a real vector is close to an integral
vector. -/
theorem exists_mult_near_int (x : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∃ z : Fin n → ℤ, ∀ i, |(k : ℝ) * x i - z i| < δ := by
  obtain ⟨y, -, φ, hφ, hy⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).tendsto_subseq
    (x := fun m : ℕ => fun i => Int.fract ((m : ℝ) * x i))
    fun m => ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff'.1 hy.cauchySeq δ hδ
  have h1 := hM (M + 1) (Nat.le_succ M)
  have h2 : φ M < φ (M + 1) := hφ (Nat.lt_succ_self M)
  refine ⟨φ (M + 1) - φ M, Nat.sub_pos_of_lt h2,
    fun i => ⌊(φ (M + 1) : ℝ) * x i⌋ - ⌊(φ M : ℝ) * x i⌋, fun i => ?_⟩
  have h3 := (dist_pi_lt_iff hδ).1 h1 i
  rw [Real.dist_eq] at h3
  have h4 : ((φ (M + 1) - φ M : ℕ) : ℝ) * x i -
      ((⌊(φ (M + 1) : ℝ) * x i⌋ - ⌊(φ M : ℝ) * x i⌋ : ℤ) : ℝ) =
      Int.fract ((φ (M + 1) : ℝ) * x i) - Int.fract ((φ M : ℝ) * x i) := by
    rw [Nat.cast_sub h2.le, Int.cast_sub, Int.fract, Int.fract]
    ring
  rw [h4]
  exact h3

/-- The triangular number `r (r + 1) / 2` is a natural number. -/
theorem exists_triangle (r : ℕ) : ∃ c : ℕ, (r : ℝ) * (r + 1) / 2 = c := by
  refine ⟨r * (r + 1) / 2, ?_⟩
  rw [Nat.cast_div (Nat.even_mul_succ_self r).two_dvd (by norm_num)]
  push_cast
  ring

/-- For `n ≥ 1`, rational budgets with `F ≥ 0` that satisfy the conditions satisfy them with integral
data after multiplication by a positive integer. -/
theorem exists_integral_data (hn : 0 < n) (α : Fin n → ℚ) (B : Finset (Fin n) → ℚ) (F : ℚ)
    (hF : 0 ≤ F) (hC : Conditions L (fun i => (α i : ℝ)) (fun T => (B T : ℝ)) F) :
    ∃ (N : ℕ) (a : Fin n → ℕ) (R F' : ℕ), 0 < N ∧ (∀ i, (a i : ℝ) ≤ N * (α i : ℝ)) ∧
      (F' : ℝ) = N * (F : ℝ) ∧ (∀ i, a i ≤ R) ∧ F' + R = ∑ i, a i ∧
      TrafficBound L (fun T => (N : ℝ) * (B T : ℝ)) (fun i => (a i : ℝ)) R := by
  classical
  obtain ⟨a, R, ha, hR, hT⟩ := hC
  obtain ⟨D, hD, hDs⟩ := exists_common_den (Finset.univ.image α ∪ L.image B ∪ {F})
  have hDα : ∀ i, ∃ z : ℤ, (D : ℝ) * (α i : ℝ) = z := fun i => by
    obtain ⟨z, hz⟩ := hDs (α i) (by simp)
    exact ⟨z, by exact_mod_cast hz⟩
  have hDB : ∀ T ∈ L, ∃ z : ℤ, (D : ℝ) * (B T : ℝ) = z := fun T hTL => by
    obtain ⟨z, hz⟩ := hDs (B T) (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem B hTL)))
    exact ⟨z, by exact_mod_cast hz⟩
  obtain ⟨zF, hzF⟩ : ∃ z : ℤ, (D : ℝ) * (F : ℝ) = z := by
    obtain ⟨z, hz⟩ := hDs F (by simp)
    exact ⟨z, by exact_mod_cast hz⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδ : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1) ^ 3) := by positivity
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = 1 / (2 * ((n : ℝ) + 1) ^ 3) := ⟨_, rfl⟩
  rw [← hδe] at hδ
  have hδ1 : δ * (2 * ((n : ℝ) + 1) ^ 3) = 1 := by
    rw [hδe]
    exact one_div_mul_cancel (by positivity)
  obtain ⟨k, hk, z, hz⟩ := exists_mult_near_int (fun i => (D : ℝ) * a i) hδ
  have hsum : ∀ T : Finset (Fin n),
      |(k : ℝ) * D * (∑ i ∈ T, a i) - ∑ i ∈ T, (z i : ℝ)| ≤ n * δ := by
    intro T
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul T _ δ fun i _ => ?_).trans ?_
    · have h := (hz i).le
      rwa [← mul_assoc] at h
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have hkD : (0 : ℝ) ≤ (k : ℝ) * D := by positivity
  have hnδ : 0 ≤ (n : ℝ) * δ := by positivity
  have hsmall : (n : ℝ) * δ + δ + (n * (n * δ) + n * (n + 1) / 2 * (n * δ)) < 1 := by
    nlinarith [mul_nonneg hn0 hδ.le, mul_nonneg (mul_nonneg hn0 hn0) hδ.le,
      mul_nonneg (mul_nonneg (mul_nonneg hn0 hn0) hn0) hδ.le]
  have hsm1 : (n : ℝ) * δ + δ < 1 := by
    have : 0 ≤ n * (n * δ) + n * ((n : ℝ) + 1) / 2 * (n * δ) := by positivity
    linarith
  have hsm2 : (n * (n * δ) + n * ((n : ℝ) + 1) / 2 * (n * δ)) < 1 := by linarith
  have hδ2 : δ < 1 := by linarith
  -- the integral data
  have hz0 : ∀ i, 0 ≤ z i := by
    intro i
    have h1 := (abs_lt.1 (hz i)).2
    have h2 : 0 ≤ (k : ℝ) * (D * a i) := by
      have := (ha i).1
      positivity
    have h3 : (-1 : ℝ) < z i := by linarith
    have h4 : (-1 : ℤ) < z i := by exact_mod_cast h3
    omega
  have hRe : |(k : ℝ) * D * R - (((∑ i, z i) - k * zF : ℤ) : ℝ)| ≤ n * δ := by
    have h1 := hsum Finset.univ
    have h2 : (k : ℝ) * D * R - (((∑ i, z i) - k * zF : ℤ) : ℝ) =
        (k : ℝ) * D * (∑ i, a i) - ∑ i, (z i : ℝ) := by
      push_cast
      rw [← hzF, hR]
      ring
    rwa [h2]
  obtain ⟨R', hR'⟩ : ∃ R' : ℤ, R' = (∑ i, z i) - k * zF := ⟨_, rfl⟩
  rw [← hR'] at hRe
  have hzR : ∀ i, z i ≤ R' := by
    intro i
    have h1 := (abs_lt.1 (hz i)).1
    have h2 := (abs_le.1 hRe).2
    have h3 : (k : ℝ) * (D * a i) ≤ k * D * R := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha i).2.2 hkD
    have h4 : (z i : ℝ) < R' + 1 := by linarith
    have h5 : z i < R' + 1 := by exact_mod_cast h4
    omega
  have hR0 : 0 ≤ R' := (hz0 ⟨0, hn⟩).trans (hzR _)
  have hzF0 : 0 ≤ zF := by
    have h1 : (0 : ℝ) ≤ zF := by
      rw [← hzF]
      have : (0 : ℝ) ≤ F := by exact_mod_cast hF
      positivity
    exact_mod_cast h1
  lift R' to ℕ using hR0
  lift zF to ℕ using hzF0
  lift z to Fin n → ℕ using hz0
  refine ⟨k * D, z, R', k * zF, Nat.mul_pos hk hD, fun i => ?_, ?_, fun i => ?_, ?_,
    fun T hTL r hr1 hrT => ?_⟩
  · obtain ⟨w, hw⟩ := hDα i
    have h1 := (abs_lt.1 (hz i)).1
    have h2 : (k : ℝ) * (D * a i) ≤ k * (D * α i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha i).2.1 (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    rw [hw] at h2
    have h3 : ((z i : ℤ) : ℝ) < ((k * w + 1 : ℤ) : ℝ) := by
      push_cast at h1 ⊢
      linarith
    have h4 : (z i : ℤ) ≤ k * w := Int.lt_add_one_iff.1 (by exact_mod_cast h3)
    have h5 : ((z i : ℤ) : ℝ) ≤ ((k * w : ℤ) : ℝ) := by exact_mod_cast h4
    push_cast at h5 ⊢
    rw [mul_assoc, hw]
    exact h5
  · push_cast at hzF ⊢
    rw [mul_assoc, hzF]
  · have h : ((z i : ℕ) : ℤ) ≤ R' := hzR i
    exact_mod_cast h
  · have h : ((k * zF + R' : ℕ) : ℤ) = ((∑ i, z i : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h
  · obtain ⟨c, hc⟩ := exists_triangle r
    obtain ⟨w, hw⟩ := hDB T hTL
    have h1 := hT T hTL r hr1 hrT
    have h2 := mul_le_mul_of_nonneg_left h1 hkD
    have h3 := (abs_le.1 (hsum T)).1
    have h4 := (abs_le.1 hRe).2
    have hrn : (r : ℝ) ≤ n := by
      exact_mod_cast hrT.trans ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hcn : (c : ℝ) ≤ n * (n + 1) / 2 := by
      rw [← hc]
      nlinarith
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    rw [hc] at h2 ⊢
    push_cast at h3 h4 ⊢
    have h5 : (r : ℝ) * (∑ i ∈ T, (z i : ℝ)) ≤ r * (k * D * ∑ i ∈ T, a i) + n * (n * δ) := by
      have h6 := mul_le_mul_of_nonneg_left (neg_le.1 h3) hr0
      have h7 := mul_le_mul_of_nonneg_right hrn hnδ
      nlinarith
    have h8 : (c : ℝ) * (k * D * R) ≤ c * R' + n * (n + 1) / 2 * (n * δ) := by
      have h6 := mul_le_mul_of_nonneg_left h4 hc0
      have h7 := mul_le_mul_of_nonneg_right hcn hnδ
      nlinarith
    have h9 : (r : ℝ) * (∑ i ∈ T, (z i : ℝ)) - c * R' < k * D * B T + 1 := by nlinarith
    rw [mul_assoc (k : ℝ), hw] at h9 ⊢
    have h10 : (r : ℤ) * (∑ i ∈ T, (z i : ℤ)) - c * R' < k * w + 1 := by exact_mod_cast h9
    exact_mod_cast Int.lt_add_one_iff.1 h10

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
  obtain ⟨N, a, R, F', hN, ha, hF', haR, hsum, hT⟩ :=
    exists_integral_data (by omega) α B F hF hC
  obtain ⟨S, C, hS, h1, h2, h3⟩ := integral_data_layers n hn L hV hL q hq a R F'
    (fun T => (N : ℝ) * (B T : ℝ)) (fun T hTL => by
      have h : (0 : ℝ) ≤ B T := by exact_mod_cast hB T hTL
      positivity) haR hsum hT
  exact ⟨N, R, S, C, hN, hS, h1.trans hF', fun i => by rw [h2]; exact ha i, h3⟩

/-- Let `n ≥ 2` and `q ≥ 2`, and let `L` contain the group of all nodes. If the incidence matrix is
totally unimodular, nonnegative budgets that satisfy the conditions are `q`-achievable. -/
theorem achievable_of_conditions (hn : 2 ≤ n) (hV : Finset.univ ∈ L)
    (hL : (incidence L).IsTotallyUnimodular) {q : ℕ} (hq : 2 ≤ q)
    {α : Fin n → ℝ} {B : Finset (Fin n) → ℝ} {F : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hB : ∀ T ∈ L, 0 ≤ B T) (hC : Conditions L α B F) :
    Achievable q L α B F := by
  obtain ⟨a, R, ha, hR, hT⟩ := hC
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (((n : ℝ) + 1) / ε)
  have hN' : (n : ℝ) + 1 ≤ N * ε := (div_le_iff₀ hε).1 hN
  have hNpos : 0 < N := by
    rcases N.eq_zero_or_pos with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hN'
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · exact h
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hR0 : 0 ≤ R := (ha ⟨0, by omega⟩).1.trans (ha ⟨0, by omega⟩).2.2
  have hfl : ∀ i, ((⌊(N : ℝ) * a i⌋₊ : ℕ) : ℝ) ≤ N * a i := fun i =>
    Nat.floor_le (mul_nonneg hN0 (ha i).1)
  have hce : (N : ℝ) * R ≤ (⌈(N : ℝ) * R⌉₊ : ℕ) := Nat.le_ceil _
  have hce' : ((⌈(N : ℝ) * R⌉₊ : ℕ) : ℝ) < N * R + 1 := Nat.ceil_lt_add_one (mul_nonneg hN0 hR0)
  have hlow : (N : ℝ) * (∑ i, a i) - n ≤ ∑ i, ((⌊(N : ℝ) * a i⌋₊ : ℕ) : ℝ) := by
    have h : ∑ i : Fin n, ((N : ℝ) * a i - 1) ≤ ∑ i, ((⌊(N : ℝ) * a i⌋₊ : ℕ) : ℝ) :=
      Finset.sum_le_sum fun i _ => (Nat.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    simpa using h
  refine ⟨N, hNpos, ?_⟩
  by_cases hcase : ⌈(N : ℝ) * R⌉₊ ≤ ∑ i, ⌊(N : ℝ) * a i⌋₊
  · obtain ⟨F', hF'⟩ := Nat.exists_eq_add_of_le hcase
    obtain ⟨S, C, -, h1, h2, h3⟩ := integral_data_layers n hn L hV hL q hq
      (fun i => ⌊(N : ℝ) * a i⌋₊) ⌈(N : ℝ) * R⌉₊ F' (fun T => (N : ℝ) * B T)
      (fun T hTL => mul_nonneg hN0 (hB T hTL))
      (fun i => (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (ha i).2.2 hN0)).trans
        (Nat.floor_le_ceil _)) (by rw [hF', add_comm]) (fun T hTL r hr1 hrT => by
        have h4 := mul_le_mul_of_nonneg_left (hT T hTL r hr1 hrT) hN0
        have h5 : ∑ i ∈ T, ((⌊(N : ℝ) * a i⌋₊ : ℕ) : ℝ) ≤ N * ∑ i ∈ T, a i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => hfl i
        have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) r)
        have h7 := mul_le_mul_of_nonneg_left hce
          (by positivity : (0 : ℝ) ≤ (r : ℝ) * (r + 1) / 2)
        nlinarith)
    refine ⟨C, ?_, fun i => ?_, fun T hTL => ?_⟩
    · have h4 : ((∑ i, ⌊(N : ℝ) * a i⌋₊ : ℕ) : ℝ) = ((⌈(N : ℝ) * R⌉₊ + F' : ℕ) : ℝ) := by
        rw [hF']
      push_cast at h4
      rw [h1, hR]
      nlinarith
    · rw [h2]
      have h4 := mul_le_mul_of_nonneg_left (ha i).2.1 hN0
      have h5 := hfl i
      nlinarith [mul_nonneg hN0 hε.le]
    · have h4 := h3 T hTL
      nlinarith [mul_nonneg hN0 hε.le]
  · obtain ⟨⟨C, hC⟩, hm⟩ := layerSuperposition_exists_and_measures n q 0 hq Fin.elim0
      fun k => k.elim0
    obtain ⟨h1, h2, h3⟩ := hm C hC
    refine ⟨C, ?_, fun i => ?_, fun T hTL => ?_⟩
    · have h4 : ((∑ i, ⌊(N : ℝ) * a i⌋₊ : ℕ) : ℝ) < ((⌈(N : ℝ) * R⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast not_le.1 hcase
      push_cast at h4
      rw [h1, hR, Fin.sum_univ_zero]
      nlinarith
    · rw [h2]
      have h4 := mul_nonneg hN0 (add_nonneg (hα i) hε.le)
      simpa using h4
    · rw [h3, Fin.sum_univ_zero]
      exact mul_nonneg hN0 (add_nonneg (hB T hTL) hε.le)

end UnimodularTrafficBudgetsForExactRepair
