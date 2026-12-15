import STEndpointWeak
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The endpoint argument for integrable real observables. -/

open Finset Filter MeasureTheory Topology
open scoped ENNReal

namespace ST

open Transfer

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {T : Z → Z} {a γ : ℝ} {X : ℕ → ℝ} {f : Z → ℝ}

namespace Endpoint

/-- Two-sided clipping approximates even a merely a.e. measurable representative. -/
private lemma bounded_approx (hf : Integrable f μ) :
    ∃ g : ℕ → Z → ℝ, (∀ k, MemLp (g k) ∞ μ) ∧
      Tendsto (fun k => ∫ z, |(f - g k) z| ∂μ) atTop (𝓝 0) := by
  let g (k : ℕ) (z : Z) := max (-(k : ℝ)) (min (f z) k)
  have hi (k : ℕ) : Integrable (g k) μ :=
    (integrable_const (-(k : ℝ))).sup (hf.inf (integrable_const (k : ℝ)))
  refine ⟨g, fun k => MemLp.of_bound (hi k).aestronglyMeasurable k
    (ae_of_all _ fun z => ?_), ?_⟩
  · rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left .., max_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (min_le_right ..)⟩
  have h : Tendsto (fun k => ∫ z, |(f - g k) z| ∂μ) atTop (𝓝 (∫ _z, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |f z| + |f z|)
      (fun k => (hf.sub (hi k)).abs.aestronglyMeasurable) (hf.abs.add hf.abs)
      (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · have hgz : |g k z| ≤ |f z| := by
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        refine abs_le.mpr ⟨le_max_of_le_right (le_min (neg_abs_le _) ?_),
          max_le ?_ ((min_le_left ..).trans (le_abs_self _))⟩
        · exact (neg_nonpos.mpr (abs_nonneg _)).trans hk
        · exact (neg_nonpos.mpr hk).trans (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_abs, Pi.sub_apply, sub_eq_add_neg]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_neg _).le.trans hgz))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |f z|] with k hk
      have hb := abs_le.mp hk
      simp only [g, Pi.sub_apply, min_eq_left hb.2, max_eq_right hb.1, sub_self, abs_zero]
  simpa only [integral_zero] using h

omit [MeasurableSpace Z] in
private lemma dist_prefix_le (hx : ∀ n, X n = 0 ∨ X n = 1)
    (T : Z → Z) (f g : Z → ℝ) (M : ℕ) (z : Z) :
    dist (orbitSum T X f M z / mass a M) (orbitSum T X g M z / mass a M) ≤
      orbitSum T X (fun x => |(f - g) x|) M z / mass a M := by
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (mass_nonneg a M)]
  apply div_le_div_of_nonneg_right _ (mass_nonneg a M)
  unfold orbitSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  have hn : 0 ≤ X n := by rcases hx n with h | h <;> simp [h]
  simp only [← mul_sub, abs_mul, abs_of_nonneg hn, Pi.sub_apply, le_refl]

omit [IsProbabilityMeasure μ] in
private lemma condExp_markov (T : Z → Z) (u : Z → ℝ) (t : ℝ) :
    t * μ.real {z | t ≤ |μ[u | invSigma T] z|} ≤ ∫ z, |u z| ∂μ := by
  have hi : Integrable (μ[u | invSigma T]) μ := integrable_condExp
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun z => abs_nonneg (μ[u | invSigma T] z))) hi.abs t
  exact h.trans (by simpa only [Real.norm_eq_abs] using
    (integral_norm_condExp_le (μ := μ) (m := invSigma T) u))

private lemma ae_eventually_close (hT : MeasurePreserving T μ μ)
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < γ) (hx : ∀ n, X n = 0 ∨ X n = 1)
    (hmult : ∀ᶠ M : ℕ in atTop, multiplierBound a γ X M) (hlag : ShellBounds a X)
    (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂μ, ∀ᶠ M in atTop,
      dist (orbitSum T X f M z / mass a M) (μ[f | invSigma T] z) < 3 * t := by
  obtain ⟨D, -, hw⟩ := prefix_weak ha ha1 hx hlag hT
  let E := {z | ¬ ∀ᶠ M in atTop,
    dist (orbitSum T X f M z / mass a M) (μ[f | invSigma T] z) < 3 * t}
  have err (g : Z → ℝ) (hg' : MemLp g ∞ μ) :
      t * μ.real E ≤ (D + 1) * ∫ z, |(f - g) z| ∂μ := by
    let A := {z | ∃ M, t < orbitSum T X (fun x => |(f - g) x|) M z / mass a M}
    let B := {z | t ≤ |μ[f - g | invSigma T] z|}
    have hgi := hg'.integrable (by simp)
    have hs : E ≤ᵐ[μ] A ∪ B := by
      filter_upwards [good_ae hT ha ha1 hg X hx hmult g (by simp) hg',
        condExp_sub hf hgi (invSigma T)] with z hz hc
      intro hbad
      by_contra h
      have hA : z ∉ A := fun hA => h (Or.inl hA)
      have hB : z ∉ B := fun hB => h (Or.inr hB)
      have hce : dist (μ[g | invSigma T] z) (μ[f | invSigma T] z) < t := by
        rw [dist_comm, Real.dist_eq]
        rw [Pi.sub_apply] at hc
        rw [← hc]
        exact lt_of_not_ge hB
      apply hbad
      filter_upwards [Metric.tendsto_nhds.mp hz t ht] with M hM
      have hd : dist (orbitSum T X f M z / mass a M) (orbitSum T X g M z / mass a M) ≤ t :=
        (dist_prefix_le hx T f g M z).trans (le_of_not_gt (fun hh => hA ⟨M, hh⟩))
      change dist (orbitSum T X g M z / mass a M) (μ[g | invSigma T] z) < t at hM
      refine lt_of_le_of_lt (dist_triangle _ (orbitSum T X g M z / mass a M) _) ?_
      have htri := dist_triangle (orbitSum T X g M z / mass a M) (μ[g | invSigma T] z)
        (μ[f | invSigma T] z)
      linarith only [hd, hM, htri, hce]
    have hmeasure : μ.real E ≤ μ.real A + μ.real B :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)).trans
        (measureReal_union_le A B)
    refine (mul_le_mul_of_nonneg_left hmeasure ht.le).trans ?_
    rw [mul_add, add_mul, one_mul]
    exact add_le_add (hw _ (hf.sub hgi).abs (fun _ => abs_nonneg _) t ht)
      (condExp_markov T (f - g) t)
  obtain ⟨g, hg', hlim⟩ := bounded_approx hf
  have hzero : t * μ.real E ≤ 0 := by
    have h := le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.const_mul (D + 1))
      (fun k => err (g k) (hg' k))
    simpa using h
  apply ae_iff.mpr
  change μ E = 0
  apply (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
  exact le_antisymm (nonpos_of_mul_nonpos_right hzero ht) measureReal_nonneg

end Endpoint

/-- Endpoint convergence with normalization by the reference mass. -/
theorem endpoint_ae (hT : MeasurePreserving T μ μ) (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < γ) (X : ℕ → ℝ) (hx : ∀ n, X n = 0 ∨ X n = 1)
    (hmult : ∀ᶠ M : ℕ in atTop, multiplierBound a γ X M) (hlag : ShellBounds a X)
    (f : Z → ℝ) (hf : Integrable f μ) :
    ∀ᵐ z ∂μ, Tendsto (fun M : ℕ =>
      (∑ n ∈ Icc 1 M, X n * f (T^[n] z)) / (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-a)))
      atTop (𝓝 ((μ[f | invSigma T]) z)) := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ =>
    Endpoint.ae_eventually_close hT ha ha1 hg hx hmult hlag hf
      (t := 1 / ((k : ℝ) + 1)) (by positivity)] with z hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  filter_upwards [hz k] with M hM
  exact hM.trans (by linarith only [hk])

end ST
