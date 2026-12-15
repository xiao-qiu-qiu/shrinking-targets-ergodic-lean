import STCounts
import STBandDecay
import STBandMeasure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Upper counting bound for the integer sequence in Theorem 2. -/

open Filter Finset MeasureTheory
open scoped Classical

namespace ST

/- The tangent bound for `x^(1-a)` at the right endpoint of a unit interval. -/
private lemma count_mass_step {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 1 ≤ x) :
    (x - 1) ^ (1 - a) + (1 - a) * x ^ (-a) ≤ x ^ (1 - a) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hs : -1 ≤ -x⁻¹ := neg_le_neg (inv_le_one_of_one_le₀ hx)
  have ht := rpow_one_add_le_one_add_mul_self hs (sub_nonneg.mpr ha1.le)
    (sub_le_self 1 ha.le)
  have he : x - 1 = x * (1 + -x⁻¹) := by field_simp; ring
  rw [he, Real.mul_rpow hp.le (by linarith)]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left ht
    (Real.rpow_nonneg hp.le _)) _).trans (le_of_eq ?_)
  rw [show x ^ (1 - a) = x * x ^ (-a) by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]]
  field_simp
  ring

private lemma count_mass_upper {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (M : ℕ) :
    (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-a)) ≤ (1 - a)⁻¹ * (M : ℝ) ^ (1 - a) := by
  rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr ha1), mul_comm]
  induction M with
  | zero =>
    simp only [Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by decide), sum_empty, mul_zero]
    positivity
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega), mul_add]
    have h := count_mass_step ha ha1 (show 1 ≤ (↑(M + 1 : ℕ) : ℝ) by
      exact_mod_cast (show 1 ≤ M + 1 by omega))
    rw [Nat.cast_succ, add_sub_cancel_right] at h
    rw [Nat.cast_succ]
    exact (add_le_add_left ih _).trans h

private lemma count_error_upper {a X M S : ℝ} (ha1 : a < 1) (hM : 1 ≤ M) (hS : 0 ≤ S)
    (hs : S ≤ (1 - a)⁻¹ * M ^ (1 - a))
    (hx : |X - S| ≤ M ^ ((1 - a) / 2) * Real.sqrt (1 + S)) :
    X ≤ (1 + 2 * (1 - a)⁻¹) * M ^ (1 - a) := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hsq : (M ^ ((1 - a) / 2)) ^ 2 = M ^ (1 - a) := by
    rw [sq, ← Real.rpow_add hp, add_halves]
  have hpow := Real.one_le_rpow hM (sub_nonneg.mpr ha1.le)
  have hroot := Real.sq_sqrt (show 0 ≤ 1 + S by positivity)
  nlinarith only [hpow, hsq, hroot, hs, hS, (le_abs_self _).trans hx,
    sq_nonneg (M ^ ((1 - a) / 2) - Real.sqrt (1 + S))]

/-- The upper bound for the full hit count, transferred to Lebesgue measure
on the unit interval via a probability with compact Fourier support. -/
theorem integer_count {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {u : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 0 < u n)
    (hg : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      1 + c * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (u (n + 1) : ℝ) / u n) :
    ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop,
      (((Icc 1 M).filter (fun n => Int.fract ((u n : ℝ) * y) < (n : ℝ) ^ (-a))).card : ℝ) ≤
        C * (M : ℝ) ^ (1 - a) := by
  obtain ⟨c, hc, hgap⟩ := hg
  obtain ⟨ν, hprob, hf, htransfer⟩ := band_measure
  let I (n : ℕ) := Set.Ico (0 : ℝ) ((n : ℝ) ^ (-a))
  have hI (n : ℕ) (hn : 1 ≤ n) : I n ⊆ Set.Ico 0 1 ∧ volume.real (I n) = (n : ℝ) ^ (-a) ∧
      ∃ F : Finset (Set ℝ), F.card ≤ 1 ∧ (∀ J ∈ F, Set.OrdConnected J) ∧ I n = ⋃ J ∈ F, J := by
    have hw := Real.rpow_le_one_of_one_le_of_nonpos
      (show (1 : ℝ) ≤ n by exact_mod_cast hn) (neg_nonpos.mpr ha.le)
    refine ⟨Set.Ico_subset_Ico le_rfl hw, ?_, {I n}, by simp, ?_, by simp⟩
    · rw [Real.volume_real_Ico_of_le (by positivity), sub_zero]
    · intro J hJ
      rw [mem_singleton.mp hJ]
      exact Set.ordConnected_Ico
  have hu' (n : ℕ) (hn : 1 ≤ n) : 0 < (u n : ℝ) := Nat.cast_pos.mpr (hu n hn)
  have hd : (1 / 2 : ℝ) < 1 := by norm_num
  have hcount := fourier_counting (ν := ν) (u := fun n => (u n : ℝ)) ha ha1
    (by norm_num) hd hc hu' hgap 1 I hI (band_decay ha hd hf) Set.univ
  apply htransfer
  filter_upwards [hcount] with y hy
  have hp := sub_pos.mpr ha1
  refine ⟨1 + 2 * (1 - a)⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hy.1 _ (half_pos hp)] with M hM h
  simp only [Set.mem_univ, filter_true, I, Set.mem_Ico, Int.fract_nonneg, true_and] at h
  let P := fun n => Int.fract ((u n : ℝ) * y) < (n : ℝ) ^ (-a)
  have he : ((Icc 1 M).filter (fun n => 1 ≤ n ∧ P n)) = (Icc 1 M).filter P := by
    exact filter_congr fun n hn => and_iff_right (mem_Icc.mp hn).1
  rw [filter_congr_decidable (Icc 1 M) (fun n => 1 ≤ n ∧ P n) _, he] at h
  exact count_error_upper ha1 (by exact_mod_cast hM)
    (sum_nonneg fun _ _ => by positivity) (count_mass_upper ha ha1 M) h

end ST
