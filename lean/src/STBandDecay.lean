import STVariance

/-! Compact Fourier support implies the logarithmic decay used in Theorem 3. -/

open MeasureTheory

namespace ST

theorem band_decay {a δ : ℝ} (ha : 0 < a) (hd : δ < 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hf : ∀ t : ℝ, 1 < |t| → (∫ y, e (t * y) ∂ν) = 0) : Decay a δ ν := by
  let q := (1 + a) / (1 - δ)
  have hq : 0 < q := div_pos (by positivity) (sub_pos.mpr hd)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 3) ^ q, fun t => ?_⟩
  have ht : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
  change ‖∫ y, e (-(t * y)) ∂ν‖ ≤ (Real.log 3) ^ q * Real.log (2 + |t|) ^ (-q)
  by_cases h : 1 < |t|
  · have hz := hf (-t) (by simpa using h)
    simp only [neg_mul] at hz
    rw [hz, norm_zero]
    positivity
  have hle := Real.log_le_log (show 0 < 2 + |t| by positivity)
    (show 2 + |t| ≤ 3 by linarith)
  calc
    _ ≤ ∫ y, ‖e (-(t * y))‖ ∂ν := norm_integral_le_integral_norm _
    _ = 1 := by simp
    _ = Real.log 3 ^ q * Real.log 3 ^ (-q) := by
      rw [← Real.rpow_add h3, add_neg_cancel, Real.rpow_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht hle (neg_nonpos.mpr hq.le)) (by positivity)

end ST
