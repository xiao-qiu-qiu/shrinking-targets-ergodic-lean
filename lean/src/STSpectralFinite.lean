import STKernel
import STWalk

/-! The finite positive-frequency expansion of the square integral, with
the near and far pairs estimated separately. -/

noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace ST.Spectral

variable {ι : Type*} {ν : Measure ℝ} [IsProbabilityMeasure ν]

private lemma expansion (s : Finset ι) (b : ι → ℂ) (w : ι → ℝ) :
    (∫ y, ‖∑ i ∈ s, b i * e (w i * y)‖ ^ 2 ∂ν) ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖b i‖ * ‖b j‖ * ‖∫ y, e ((w i - w j) * y) ∂ν‖ := by
  let g (i j : ι) (y : ℝ) := b i * conj (b j) * e ((w i - w j) * y)
  have hg (i j : ι) : Integrable (g i j) ν := by
    have hc : Continuous fun y => e ((w i - w j) * y) := by fun_prop
    exact (Integrable.of_bound hc.aestronglyMeasurable 1
      (ae_of_all _ fun y => (norm_e _).le)).const_mul _
  have hg' (i : ι) (_ : i ∈ s) : Integrable (fun y => ∑ j ∈ s, g i j y) ν :=
    integrable_finsetSum s fun j _ => hg i j
  have hexp (y : ℝ) :
      ((‖∑ i ∈ s, b i * e (w i * y)‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, g i j y := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold g
    rw [map_mul, sub_mul, e_sub]
    ring
  have hint : ((∫ y, ‖∑ i ∈ s, b i * e (w i * y)‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ∫ y, g i j y ∂ν := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finsetSum s hg']
    exact sum_congr rfl fun i _ => integral_finsetSum s fun j _ => hg i j
  calc
    _ ≤ ‖((∫ y, ‖∑ i ∈ s, b i * e (w i * y)‖ ^ 2 ∂ν : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by
      rw [hint]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
      refine sum_le_sum fun j _ => ?_
      unfold g
      rw [integral_const_mul, norm_mul, norm_mul, Complex.norm_conj]

private lemma amp_interpolate {σ L : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L)
    {h : ℕ} {z : ℂ} (hz : ‖z‖ ≤ σ ∧ ‖z‖ ≤ L / h) :
    ‖z‖ ≤ Real.sqrt (σ * L) / Real.sqrt h := by
  rw [← Real.sqrt_div (mul_nonneg hσ hL)]
  apply Real.le_sqrt_of_sq_le
  rw [sq, mul_div_assoc]
  exact mul_le_mul hz.1 hz.2 (norm_nonneg _) hσ

private lemma pair_bound {σ L D T : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hdec : ∀ t : ℝ, T < |t| → ‖∫ y, e (t * y) ∂ν‖ ≤ D)
    {h k : ℕ} {z z' : ℂ} (hz : ‖z‖ ≤ σ ∧ ‖z‖ ≤ L / h)
    (hz' : ‖z'‖ ≤ σ ∧ ‖z'‖ ≤ L / k) (t : ℝ) :
    ‖z‖ * ‖z'‖ * ‖∫ y, e (t * y) ∂ν‖ ≤
      σ * L * (if |t| ≤ T then 1 / (Real.sqrt h * Real.sqrt k) else 0) +
      ‖z‖ * ‖z'‖ * D := by
  by_cases ht : |t| ≤ T
  · have hν : ‖∫ y, e (t * y) ∂ν‖ ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => e (t * y))
        (C := 1) (ae_of_all _ fun _ => (norm_e _).le)
      simpa only [probReal_univ, mul_one] using h
    rw [ite_eq_left ht]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ ‖z‖ * ‖z'‖ := mul_le_of_le_one_right (by positivity) hν
      _ ≤ Real.sqrt (σ * L) / Real.sqrt h * (Real.sqrt (σ * L) / Real.sqrt k) :=
        mul_le_mul (amp_interpolate hσ hL hz) (amp_interpolate hσ hL hz')
          (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (mul_nonneg hσ hL), ← mul_div_assoc, mul_one]
  · rw [ite_eq_right ht, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (hdec t (lt_of_not_ge ht)) (by positivity)

/-- The near contribution uses the labelled graph weight. For the far
contribution the absolute coefficient sum suffices. -/
theorem split (s : Finset ι) (b : ι → ℂ) (w : ι → ℝ) (freq : ι → ℕ)
    {σ L D T : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hdec : ∀ t : ℝ, T < |t| → ‖∫ y, e (t * y) ∂ν‖ ≤ D)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ σ ∧ ‖b i‖ ≤ L / freq i) :
    (∫ y, ‖∑ i ∈ s, b i * e (w i * y)‖ ^ 2 ∂ν) ≤
      σ * L * (∑ i ∈ s, ∑ j ∈ s, if |w i - w j| ≤ T then
        1 / (Real.sqrt (freq i) * Real.sqrt (freq j)) else 0) +
      (∑ i ∈ s, ‖b i‖) ^ 2 * D := by
  refine (expansion s b w).trans ?_
  rw [sq, sum_mul_sum]
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    pair_bound hσ hL hD hdec (hb i hi) (hb j hj) (w i - w j)

end ST.Spectral
