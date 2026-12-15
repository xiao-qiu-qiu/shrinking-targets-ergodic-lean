import STKernel
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! A probability measure with compactly supported characteristic function
whose null sets on the unit interval are Lebesgue null. -/

noncomputable section
open MeasureTheory Filter
open scoped FourierTransform SchwartzMap ENNReal
namespace ST

private def bandBump : ContDiffBump (0 : ℝ) := ⟨1 / 64, 1 / 32, by norm_num, by norm_num⟩

private def bandTest : 𝓢(ℝ, ℂ) :=
  (bandBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bandBump.contDiff)

private lemma bandTest_apply (x : ℝ) : bandTest x = (bandBump x : ℂ) := rfl

private lemma bandTest_zero {x : ℝ} (hx : 1 / 32 ≤ |x|) : bandTest x = 0 := by
  have hd : bandBump.rOut ≤ dist x 0 := by
    rw [Real.dist_eq, sub_zero]
    exact hx
  rw [bandTest_apply, bandBump.zero_of_le_dist hd, Complex.ofReal_zero]

private lemma band_translate (f : 𝓢(ℝ, ℂ)) (t y : ℝ) :
    𝓕 (f.compSubConstCLM ℂ (-t)) y = e (t * y) * 𝓕 f y := by
  have h := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (f : ℝ → ℂ) t) y
  simpa only [SchwartzMap.fourier_coe, Real.fourier_real_eq, Fourier.fourierIntegral_def,
    Function.comp_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, Circle.smul_def,
    smul_eq_mul, e] using h

private lemma band_off {t : ℝ} (ht : 1 < |t|) :
    (∫ y : ℝ, ‖𝓕 bandTest y‖ ^ 2 • e (t * y)) = 0 := by
  let g := bandTest.compSubConstCLM ℂ (-t)
  have hdisj (x : ℝ) : inner ℂ (bandTest x) (g x) = 0 := by
    by_cases hx : 1 / 32 ≤ |x|
    · rw [bandTest_zero hx, inner_zero_left]
    have htri : |t| ≤ |x + t| + |x| := by simpa using abs_sub_le (x + t) 0 x
    have hxt : 1 / 32 ≤ |x + t| := by linarith
    unfold g
    rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, bandTest_zero hxt, inner_zero_right]
  calc
    _ = ∫ y : ℝ, inner ℂ (𝓕 bandTest y) (𝓕 g y) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [g]
      rw [band_translate, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
        Complex.real_smul, Complex.ofReal_pow, mul_comm]
    _ = ∫ x : ℝ, inner ℂ (bandTest x) (g x) :=
      SchwartzMap.integral_inner_fourier_fourier bandTest g
    _ = 0 := by simp_rw [hdisj, integral_zero]

private lemma band_nonzero {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : 𝓕 bandTest y ≠ 0 := by
  let g (x : ℝ) := e (-(x * y)) * bandTest x
  have hc : Continuous g := (cont_e.comp (by fun_prop : Continuous fun x : ℝ => -(x * y))).mul
    bandTest.continuous
  have hi : Integrable g volume :=
    bandTest.integrable.mono hc.aestronglyMeasurable (ae_of_all _ fun x => by
      simp only [g, norm_mul, norm_e, one_mul, le_refl])
  have hnn (x : ℝ) : 0 ≤ (g x).re := by
    by_cases hx : 1 / 32 ≤ |x|
    · simp [g, bandTest_zero hx]
    have h := (Complex.abs_re_le_norm (e (-(x * y)) - 1)).trans (chord_upper _)
    rw [Complex.sub_re, Complex.one_re, abs_neg, abs_mul, abs_of_nonneg hy.1] at h
    have hre : 0 ≤ (e (-(x * y))).re := by
      linarith [(abs_le.mp h).1, mul_le_of_le_one_right (abs_nonneg x) hy.2]
    simp only [g, bandTest_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_nonneg hre bandBump.nonneg
  have hzero : (g 0).re ≠ 0 := by
    have h0 := bandBump.one_of_mem_closedBall (Metric.mem_closedBall_self bandBump.rIn_pos.le)
    simp [g, bandTest_apply, h0, e]
  have hpos : 0 < ∫ x, (g x).re :=
    integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp hc) hi.re hnn hzero
  have heq : 𝓕 bandTest y = ∫ x, g x := by
    simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq, Circle.smul_def, smul_eq_mul, g, e]
  have hre : (∫ x, (g x).re) = (𝓕 bandTest y).re := by
    rw [heq]
    exact integral_re hi
  intro h
  rw [hre, h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- A band-limited probability measure dominating Lebesgue measure on `[0,1]`
in the sense of absolute continuity. -/
theorem band_measure :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ t : ℝ, 1 < |t| → (∫ y, e (t * y) ∂ν) = 0) ∧
      (∀ p : ℝ → Prop, (∀ᵐ y ∂ν, p y) → ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 1), p y) := by
  let r (y : ℝ) := ‖𝓕 bandTest y‖ ^ 2
  have hc : Continuous r := (𝓕 bandTest).continuous.norm.pow 2
  have hi : Integrable r volume := ((𝓕 bandTest).memLp 2 volume).norm.integrable_sq
  have hr (y : ℝ) : 0 ≤ r y := sq_nonneg _
  have hpos (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 < r y :=
    pow_pos (norm_pos_iff.mpr (band_nonzero hy)) 2
  have htotal : 0 < ∫ y, r y :=
    integral_pos_of_integrable_nonneg_ne_zero hc hi hr (hpos 0 (by simp)).ne'
  let c := (∫ y, r y)⁻¹
  have hcv : 0 < c := inv_pos.mpr htotal
  let d (y : ℝ) := ENNReal.ofReal (c * r y)
  have hd : Measurable d := (measurable_const.mul hc.measurable).ennreal_ofReal
  have hnn (y : ℝ) : 0 ≤ c * r y := mul_nonneg hcv.le (hr y)
  refine ⟨volume.withDensity d, ⟨?_⟩, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold d
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c) (ae_of_all _ hnn),
      integral_const_mul, inv_mul_cancel₀ htotal.ne', ENNReal.ofReal_one]
  · intro t ht
    rw [integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [d, ENNReal.toReal_ofReal (hnn _), mul_smul, integral_smul]
    exact (congrArg (c • ·) (band_off ht)).trans (smul_zero c)
  · intro p hp
    rw [ae_withDensity_iff hd] at hp
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hp.mono fun y hy hy' => hy (ENNReal.ofReal_pos.mpr (mul_pos hcv (hpos y hy'))).ne'

end ST
