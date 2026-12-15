import STTransferFinite
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integration of finite forward orbit estimates on a probability space. -/

open Finset MeasureTheory

noncomputable section
namespace ST.Transfer

variable {Z : Type*}

def orbitSum (T : Z → Z) (w : ℕ → ℝ) (f : Z → ℝ) (M : ℕ) (z : Z) : ℝ :=
  ∑ n ∈ Icc 1 M, w n * f (T^[n] z)

variable [MeasurableSpace Z] {μ : Measure Z} {T : Z → Z} {f : Z → ℝ}

lemma integrable_orbitSum (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (w : ℕ → ℝ) (M : ℕ) : Integrable (orbitSum T w f M) μ :=
  integrable_finsetSum _ fun n _ =>
    ((hT.iterate n).integrable_comp_of_integrable hf).const_mul (w n)

private lemma integral_shift (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∫ z, f (T z) ∂μ = ∫ z, f z ∂μ := by
  rw [← integral_map hT.aemeasurable (hT.map_eq.symm ▸ hf.aestronglyMeasurable), hT.map_eq]

lemma integral_abs_orbitSum_le (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (w : ℕ → ℝ) (M : ℕ) :
    ∫ z, |orbitSum T w f M z| ∂μ ≤ (∑ n ∈ Icc 1 M, |w n|) * ∫ z, |f z| ∂μ := by
  have hi (n : ℕ) (_ : n ∈ Icc 1 M) :
      Integrable (fun z => |w n * f (T^[n] z)|) μ :=
    (((hT.iterate n).integrable_comp_of_integrable hf).const_mul (w n)).abs
  calc
    _ ≤ ∫ z, ∑ n ∈ Icc 1 M, |w n * f (T^[n] z)| ∂μ :=
      integral_mono (integrable_orbitSum hT hf w M).abs (integrable_finsetSum _ hi)
        fun z => abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [integral_finsetSum _ hi, sum_mul]
      refine sum_congr rfl fun n _ => ?_
      simp_rw [abs_mul, integral_const_mul, integral_shift (hT.iterate n) hf.abs]

variable [IsProbabilityMeasure μ] {M : ℕ} {w : ℕ → ℝ} {A B : ℝ}

/-- A bounded observable gains the multiplier saving in `L¹` using `M` forward
translates. The estimate needs only the bound on the observable and integrability. -/
lemma integral_abs_orbitSum_of_bounded (hT : MeasurePreserving T μ μ)
    (hM : 0 < M) (hm : ∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, (w n : ℂ) *
      (Real.fourierChar ((n : ℝ) * θ) : ℂ)‖ ≤ A)
    (hf : Integrable f μ) (hb : ∀ z, |f z| ≤ B) :
    ∫ z, |orbitSum T w f M z| ∂μ ≤ 2 * A * B := by
  have hi := (integrable_orbitSum hT hf w M).abs
  have hj (j : ℕ) (_ : j ∈ range M) :
      Integrable (fun z => |orbitSum T w f M (T^[j] z)|) μ :=
    (hT.iterate j).integrable_comp_of_integrable hi
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)
  calc
    _ = ∫ z, ∑ j ∈ range M, |orbitSum T w f M (T^[j] z)| ∂μ := by
      rw [integral_finsetSum _ hj]
      simp_rw [integral_shift (hT.iterate _) hi]
      simp [nsmul_eq_mul]
    _ ≤ ∫ _z, (M : ℝ) * (2 * A * B) ∂μ := by
      refine integral_mono (integrable_finsetSum _ hj) (integrable_const _) fun z => ?_
      simpa only [orbitSum, Function.iterate_add_apply] using
        segment_bound hM hm (fun j => f (T^[j] z)) (fun j => hb (T^[j] z))
    _ = _ := by simp

/-- Truncation separates the multiplier estimate from the contribution of the tail. -/
lemma integral_abs_orbitSum_trunc (hT : MeasurePreserving T μ μ)
    (hM : 0 < M) (hm : ∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, (w n : ℂ) *
      (Real.fourierChar ((n : ℝ) * θ) : ℂ)‖ ≤ A)
    (hf : Integrable f μ) (hf0 : ∀ z, 0 ≤ f z) (hB : 0 < B)
    {r : ℝ} (hr : 1 < r) (hfr : Integrable (fun z => ‖f z‖ ^ r) μ) :
    ∫ z, |orbitSum T w f M z| ∂μ ≤ 2 * A * B +
      (∑ n ∈ Icc 1 M, |w n|) * (B ^ (1 - r) * ∫ z, ‖f z‖ ^ r ∂μ) := by
  let g (z : Z) := min (f z) B
  have hg : Integrable g μ := hf.inf (integrable_const B)
  have hgb : ∀ z, |g z| ≤ B := fun z => by
    rw [abs_of_nonneg (le_min (hf0 z) hB.le : 0 ≤ g z)]
    exact min_le_right ..
  have htail : ∫ z, |(f - g) z| ∂μ ≤ B ^ (1 - r) * ∫ z, ‖f z‖ ^ r ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hf.sub hg).abs (hfr.const_mul _) fun z => ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hf0 z), g]
    rcases le_total (f z) B with h | h
    · rw [min_eq_left h, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (hf0 z) _)
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ ≤ f z := sub_le_self _ hB.le
      _ = (f z) ^ (1 - r) * (f z) ^ r := by
        rw [← Real.rpow_add (hB.trans_le h), sub_add_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hB h (sub_nonpos.mpr hr.le))
        (Real.rpow_nonneg (hf0 z) _)
  have hi := (integrable_orbitSum hT hg w M).abs
  have hj := (integrable_orbitSum hT (hf.sub hg) w M).abs
  calc
    _ ≤ ∫ z, |orbitSum T w g M z| + |orbitSum T w (f - g) M z| ∂μ := by
      refine integral_mono (integrable_orbitSum hT hf w M).abs (hi.add hj) fun z => ?_
      have e : orbitSum T w f M z = orbitSum T w g M z + orbitSum T w (f - g) M z := by
        simp only [orbitSum, Pi.sub_apply, mul_sub, sum_sub_distrib, add_sub_cancel]
      rw [e]
      exact abs_add_le ..
    _ ≤ _ := by
      rw [integral_add hi hj]
      exact add_le_add (integral_abs_orbitSum_of_bounded hT hM hm hg hgb)
        ((integral_abs_orbitSum_le hT (hf.sub hg) w M).trans
          (mul_le_mul_of_nonneg_left htail (sum_nonneg fun _ _ => abs_nonneg _)))

end ST.Transfer
