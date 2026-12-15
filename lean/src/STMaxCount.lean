import STMaxCountEnergy
import Mathlib.Analysis.SpecificLimits.Normed

/-!
For each positive exponent `d`, the shell costs divided by `2^(dk)` are
summable almost everywhere. Intersect over a countable sequence tending to
zero, then absorb the finite sum in the remaining power of the endpoint.
-/

open Filter Finset MeasureTheory
open scoped Classical ENNReal

namespace ST

namespace MaxCount

variable {ν : Measure ℝ}

private lemma ae_summable {F : ℕ → ℝ → ℝ} (hi : ∀ k, Integrable (F k) ν)
    (hn : ∀ k y, 0 ≤ F k y) (hs : Summable fun k => ∫ y, F k y ∂ν) :
    ∀ᵐ y ∂ν, Summable fun k => F k y := by
  have hm : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (F k y)) ν :=
    fun k => (hi k).aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ y, ∑' k, ENNReal.ofReal (F k y) ∂ν) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (k : ℕ) : (∫⁻ y, ENNReal.ofReal (F k y) ∂ν) = ENNReal.ofReal (∫ y, F k y ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (hn k))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (hn k)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with y hy
  have h := ENNReal.summable_toReal hy.ne
  simpa only [ENNReal.toReal_ofReal (hn _ _)] using h

variable [IsProbabilityMeasure ν] {a : ℝ} {X : ℕ → ℝ → ℝ}

lemma ae_summable_weighted (ha : 0 < a) (ha1 : a < 1)
    (hm : ∀ n, Measurable (X n)) (hb : ∀ n y, |X n y| ≤ 1)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, variance ν a X ε N)
    (A : Set ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ y ∂ν, Summable fun k => weighted a A X d k y := by
  refine ae_summable (F := weighted a A X d)
    (fun k => (integrable_cost A a hm hb k).div_const _) (weighted_nonneg a A X d) ?_
  have hratio : ‖(2 : ℝ) ^ (d / 2) / (2 : ℝ) ^ d‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  apply ((summable_pow_mul_geometric_of_norm_lt_one 2 hratio).mul_left 10).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  have hN : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [eventually_ge_atTop 1, hN.eventually (hv (d / 2) (by positivity))] with k hk h
  rw [Real.norm_of_nonneg (integral_nonneg (weighted_nonneg a A X d k))]
  unfold weighted
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (integral_cost_le A ha ha1 hm hb (half_pos hd) hk h)
    (by positivity)).trans (le_of_eq ?_)
  rw [div_pow]
  ring

lemma count_of_summable (A : Set ℕ) {d ε y : ℝ} (hd : 0 < d) (he : d < ε)
    (hs : Summable fun k => weighted a A X d k y) :
    ∀ᶠ M : ℕ in atTop, |discrepancy a A X 1 (M + 1) y| ≤
      (M : ℝ) ^ ε * Real.sqrt (mass a A (M + 1)) := by
  have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (ε - d)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (∑' k, weighted a A X d k y))] with M hM h
  have hsum := hs.sum_le_tsum (range M) (fun k _ => weighted_nonneg a A X d k y)
  refine (shells_le a A X hd y M M (M + 1) (by omega) le_rfl M.lt_two_pow_self).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_right (hsum.trans h) (by positivity)).trans (le_of_eq ?_)
  have hpos : 0 < (M : ℝ) := by exact_mod_cast hM
  rw [← Real.rpow_add hpos, sub_add_cancel]

end MaxCount

open MaxCount

/-- The almost sure counting estimate of Theorem 3, for each fixed `A`.
Only the shell variance hypothesis uses the distribution of the targets. -/
theorem count_of_variance {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) {X : ℕ → ℝ → ℝ}
    (hm : ∀ n, Measurable (X n)) (hb : ∀ n y, |X n y| ≤ 1)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Ico N (2*N) →
      (∫ y, (∑ n ∈ B, (X n y - (n:ℝ)^(-a)))^2 ∂ν) ≤ B.card * (N:ℝ)^(-a + ε))
    (A : Set ℕ) : ∀ᵐ y ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      |∑ n ∈ Finset.Icc 1 M with n ∈ A, (X n y - (n:ℝ)^(-a))| ≤
        (M:ℝ)^ε * Real.sqrt (1 + ∑ n ∈ Finset.Icc 1 M with n ∈ A, (n:ℝ)^(-a)) := by
  have hall : ∀ᵐ y ∂ν, ∀ j : ℕ, Summable fun k => weighted a A X (1 / (j + 1 : ℝ)) k y :=
    ae_all_iff.mpr fun j => ae_summable_weighted ha ha1 hm hb hv A (by positivity)
  filter_upwards [hall] with y hy
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [count_of_summable A (by positivity) hj (hy j)] with M hM
  have he : Ico 1 (M + 1) = Icc 1 M := Ico_succ_right_eq_Icc 1 M
  simpa only [discrepancy, mass, block, he] using hM

end ST
