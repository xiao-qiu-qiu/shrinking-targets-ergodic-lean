import STBirkhoff
import STGoodDecay

/-! From a uniform power saving for the centered multiplier to pointwise convergence. -/

open Finset Filter MeasureTheory Topology
open scoped ENNReal

namespace ST

open Transfer

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {T : Z → Z}

private lemma good_ae_nonneg (hT : MeasurePreserving T μ μ) {a γ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < γ) (X : ℕ → ℝ) (hx : ∀ n, 0 ≤ X n)
    (hmult : ∀ᶠ M : ℕ in atTop, multiplierBound a γ X M)
    (f : Z → ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hf : MemLp f p μ) (hf0 : ∀ z, 0 ≤ f z) :
    ∀ᵐ z ∂μ, Tendsto (fun M => orbitSum T X f M z / mass a M)
      atTop (𝓝 ((μ[f | invSigma T]) z)) := by
  obtain ⟨q, hq, hres⟩ := residual_ae_on_powers hT ha hg hx hmult hp hf hf0
  filter_upwards [hres, birkhoff_ae hT (hf.integrable hp.le)] with z hr hb
  have hw := weighted_tendsto ha ha1 (u := fun n => f (T^[n] z)) hb
  have hm : Monotone fun M => orbitSum T X f M z := by
    apply monotone_nat_of_le_succ
    intro M
    unfold orbitSum
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    exact le_add_of_nonneg_right (mul_nonneg (hx _) (hf0 _))
  have h0 (M : ℕ) : 0 ≤ orbitSum T X f M z :=
    sum_nonneg fun n _ => mul_nonneg (hx n) (hf0 _)
  refine tendsto_of_powers ha hq hm h0 ?_
  have ht : Tendsto (fun k : ℕ => k ^ q) atTop atTop := tendsto_pow_atTop hq
  have h := hr.add (hw.comp ht)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply, orbitSum, Transfer.residual, sub_mul, sum_sub_distrib,
    sub_div, sub_add_cancel]

/-- For every real `Lᵖ` observable with `1 < p ≤ ∞`, the selector averages
normalized by the reference mass converge almost everywhere to the invariant
conditional expectation. All hypotheses on the multiplier concern finite sums. -/
theorem good_ae (hT : MeasurePreserving T μ μ) {a γ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < γ)
    (X : ℕ → ℝ) (hx : ∀ n, X n = 0 ∨ X n = 1)
    (hmult : ∀ᶠ M : ℕ in atTop, ∀ θ : ℝ,
      ‖∑ n ∈ Icc 1 M, ((X n - (n : ℝ) ^ (-a) : ℝ) : ℂ) *
        (Real.fourierChar ((n : ℝ) * θ) : ℂ)‖ ≤ (M : ℝ) ^ (1 - a - γ))
    (f : Z → ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hf : MemLp f p μ) :
    ∀ᵐ z ∂μ, Tendsto (fun M : ℕ =>
      (∑ n ∈ Icc 1 M, X n * f (T^[n] z)) / (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-a)))
      atTop (𝓝 ((μ[f | invSigma T]) z)) := by
  have hx0 (n : ℕ) : 0 ≤ X n := by rcases hx n with h | h <;> simp [h]
  let u (z : Z) := max (f z) 0
  let v (z : Z) := max (-f z) 0
  have he : f = u - v := by
    funext z
    change f z = max (f z) 0 - max (-f z) 0
    rcases le_total (f z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  have hce : μ[f | invSigma T] =ᵐ[μ] μ[u | invSigma T] - μ[v | invSigma T] := by
    rw [he]
    exact condExp_sub (hf.pos_part.integrable hp.le) (hf.neg_part.integrable hp.le) _
  filter_upwards [good_ae_nonneg hT ha ha1 hg X hx0 hmult u hp hf.pos_part
      (fun _ => le_max_right ..),
    good_ae_nonneg hT ha ha1 hg X hx0 hmult v hp hf.neg_part
      (fun _ => le_max_right ..), hce] with z hu hv hc
  rw [hc, Pi.sub_apply]
  refine (hu.sub hv).congr' (Eventually.of_forall fun M => ?_)
  rw [he]
  simp only [orbitSum, mass, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_div]

end ST
