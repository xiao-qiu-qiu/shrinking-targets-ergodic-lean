import STTransfer
import STGoodWeights
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Power decay in `L¹` and an almost sure polynomial subsequence. -/

open Finset Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section
namespace ST.Transfer

def residual (a : ℝ) (X : ℕ → ℝ) (n : ℕ) : ℝ := X n - (n : ℝ) ^ (-a)

def multiplierBound (a γ : ℝ) (X : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, (residual a X n : ℂ) *
    (Real.fourierChar ((n : ℝ) * θ) : ℂ)‖ ≤ (M : ℝ) ^ (1 - a - γ)

variable {a γ : ℝ} {X : ℕ → ℝ} {M : ℕ}

/-- At zero frequency the same estimate controls the total mass of the selector. -/
lemma sum_abs_residual_le (ha : 0 < a) (hg : 0 < γ) (hx : ∀ n, 0 ≤ X n)
    (hM : 0 < M) (hm : multiplierBound a γ X M) :
    ∑ n ∈ Icc 1 M, |residual a X n| ≤ 3 * mass a M := by
  have h := hm 0
  simp only [mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at h
  have h1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hs : ∑ n ∈ Icc 1 M, residual a X n ≤ mass a M :=
    (le_abs_self _).trans (h.trans ((Real.rpow_le_rpow_of_exponent_le h1
      (sub_le_self _ hg.le)).trans (mass_lower ha hM)))
  calc
    _ ≤ ∑ n ∈ Icc 1 M, (residual a X n + 2 * (n : ℝ) ^ (-a)) := by
      refine sum_le_sum fun n _ => ?_
      have hn := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (-a)
      unfold residual
      exact abs_le.mpr ⟨by linarith only [hx n], by linarith only [hn]⟩
    _ = (∑ n ∈ Icc 1 M, residual a X n) + 2 * mass a M := by
      rw [sum_add_distrib, ← mul_sum, mass]
    _ ≤ _ := by linarith only [hs]

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {T : Z → Z} {f : Z → ℝ} {p : ℝ≥0∞}

/-- Choose the cutoff `M ^ (γ / r)` so that the two errors have the same exponent. -/
lemma residual_decay (hT : MeasurePreserving T μ μ) (ha : 0 < a) (hg : 0 < γ)
    (hx : ∀ n, 0 ≤ X n) (hM : 0 < M) (hm : multiplierBound a γ X M)
    (hf : Integrable f μ) (hf0 : ∀ z, 0 ≤ f z)
    {r : ℝ} (hr : 1 < r) (hfr : Integrable (fun z => ‖f z‖ ^ r) μ) :
    ∫ z, ‖orbitSum T (residual a X) f M z / mass a M‖ ∂μ ≤
      (2 + 3 * ∫ z, ‖f z‖ ^ r ∂μ) * (M : ℝ) ^ (-(γ - γ / r)) := by
  have hm' := mass_pos ha hM
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hr' : 0 < r := zero_lt_one.trans hr
  let B := (M : ℝ) ^ (γ / r)
  let D := (M : ℝ) ^ (-(γ - γ / r))
  let F := ∫ z, ‖f z‖ ^ r ∂μ
  have hB : 0 < B := Real.rpow_pos_of_pos hM' _
  have hD : 0 < D := Real.rpow_pos_of_pos hM' _
  have hF : 0 ≤ F := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have e : B ^ (1 - r) = D := by
    unfold B D
    rw [← Real.rpow_mul hM'.le, mul_sub, mul_one, div_mul_cancel₀ _ hr'.ne', neg_sub]
  have hsmall : (M : ℝ) ^ (1 - a - γ) * B ≤ mass a M * D := by
    calc
      _ = (M : ℝ) ^ (1 - a) * D := by
        unfold B D
        rw [← Real.rpow_add hM', ← Real.rpow_add hM']
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mass_lower ha hM) hD.le
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos hm', integral_div]
  rw [div_le_iff₀ hm']
  have h := integral_abs_orbitSum_trunc hT hM (w := residual a X) hm hf hf0 hB hr hfr
  rw [e, mul_assoc 2] at h
  refine h.trans ?_
  calc
    _ ≤ 2 * (mass a M * D) + (3 * mass a M) * (D * F) :=
      add_le_add (mul_le_mul_of_nonneg_left hsmall (by norm_num))
        (mul_le_mul_of_nonneg_right (sum_abs_residual_le ha hg hx hM hm)
          (mul_nonneg hD.le hF))
    _ = (2 + 3 * F) * D * mass a M := by ring

omit [IsProbabilityMeasure μ] in
private lemma ae_zero_of_summable {u : ℕ → Z → ℝ} (hi : ∀ k, Integrable (u k) μ)
    (hs : Summable fun k => ∫ z, ‖u k z‖ ∂μ) :
    ∀ᵐ z ∂μ, Tendsto (fun k => u k z) atTop (𝓝 0) := by
  have hnorm (k : ℕ) : eLpNorm (u k) 1 μ = ENNReal.ofReal (∫ z, ‖u k z‖ ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hi k).aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm (hi k)]
  have hsum : ∑' k, eLpNorm (u k) 1 μ ≠ ∞ := by
    simp_rw [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => integral_nonneg fun z => norm_nonneg (u k z)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hsum] with z hz
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hz.tendsto_atTop_zero

omit [IsProbabilityMeasure μ] in
private lemma ae_zero_on_powers {u : ℕ → Z → ℝ} (hi : ∀ M, Integrable (u M) μ)
    {d C : ℝ} (hd : 0 < d)
    (hbound : ∀ᶠ M : ℕ in atTop, ∫ z, ‖u M z‖ ∂μ ≤ C * (M : ℝ) ^ (-d)) :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ᵐ z ∂μ, Tendsto (fun k : ℕ => u (k ^ q) z) atTop (𝓝 0) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / d)
  have hq0 : q ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp ((one_div_pos.mpr hd).trans hq))
  have hq' : (q : ℝ) * (-d) < -1 := by
    rw [mul_neg, neg_lt_neg_iff]
    exact (div_lt_iff₀ hd).mp hq
  refine ⟨q, hq0, ae_zero_of_summable (u := fun k => u (k ^ q)) (fun k => hi _) ?_⟩
  apply Summable.of_norm_bounded_eventually ((Real.summable_nat_rpow.mpr hq').mul_left C)
  rw [Nat.cofinite_eq_atTop]
  have ht : Tendsto (fun k : ℕ => k ^ q) atTop atTop := tendsto_pow_atTop hq0
  filter_upwards [ht.eventually hbound] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    Real.rpow_natCast_mul (Nat.cast_nonneg k)]
  simpa only [Nat.cast_pow] using hk

theorem residual_ae_on_powers (hT : MeasurePreserving T μ μ) (ha : 0 < a) (hg : 0 < γ)
    (hx : ∀ n, 0 ≤ X n) (hmult : ∀ᶠ M : ℕ in atTop, multiplierBound a γ X M)
    (hp : 1 < p) (hf : MemLp f p μ) (hf0 : ∀ z, 0 ≤ f z) :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ᵐ z ∂μ, Tendsto
      (fun k : ℕ => orbitSum T (residual a X) f (k ^ q) z / mass a (k ^ q))
      atTop (𝓝 0) := by
  obtain ⟨s, hs, hsp⟩ := exists_between hp
  have hr : 1 < s.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
      (hsp.trans_le le_top).ne).mpr hs
  have hfr := (hf.mono_exponent hsp.le).integrable_norm_rpow'
  have hd := sub_pos.mpr (div_lt_self hg hr)
  refine ae_zero_on_powers (u := fun M z => orbitSum T (residual a X) f M z / mass a M)
    (fun M => (integrable_orbitSum hT (hf.integrable hp.le) _ M).div_const _)
    (C := 2 + 3 * ∫ z, ‖f z‖ ^ s.toReal ∂μ) hd ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hmult] with M hM hm
  exact residual_decay hT ha hg hx hM hm (hf.integrable hp.le) hf0 hr hfr

end ST.Transfer
