import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pointwise ergodic theorem

For a centered observable `g` and `a > 0`, the set on which the partial sums of
`g - a` are unbounded above is invariant. The maximal ergodic theorem on the
restriction to this set forces it to be null. Apply this to both signs of `g`
and a countable sequence of slopes tending to zero.
-/

open MeasureTheory Set Filter Topology

namespace ST

variable {Z : Type*} [m : MeasurableSpace Z]

/-- The σ-algebra of measurable sets `s` satisfying `T ⁻¹' s = s`. -/
@[instance_reducible]
def invSigma (T : Z → Z) : MeasurableSpace Z := MeasurableSpace.invariants T

theorem invSigma_le (T : Z → Z) : invSigma T ≤ m :=
  MeasurableSpace.invariants_le T

theorem measurableSet_invSigma {T : Z → Z} {s : Set Z} :
    MeasurableSet[invSigma T] s ↔ MeasurableSet s ∧ T ⁻¹' s = s :=
  Iff.rfl

omit m in
private lemma bddAbove_shift_iff (T : Z → Z) (g : Z → ℝ) (z : Z) :
    BddAbove (range fun n => birkhoffSum T g n (T z)) ↔
      BddAbove (range fun n => birkhoffSum T g n z) := by
  simp only [bddAbove_def, forall_mem_range]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max 0 (g z + C), ?_⟩
    rintro (_ | n)
    · rw [birkhoffSum_zero_apply]
      exact le_max_left ..
    · rw [birkhoffSum_succ_apply']
      exact (add_le_add le_rfl (hC n)).trans (le_max_right ..)
  · rintro ⟨C, hC⟩
    refine ⟨C - g z, fun n => ?_⟩
    rw [le_sub_iff_add_le, add_comm, ← birkhoffSum_succ_apply']
    exact hC (n + 1)

variable {μ : Measure Z} [IsProbabilityMeasure μ] {T : Z → Z}

private lemma ae_bddAbove_centered (hT : MeasurePreserving T μ μ)
    {g : Z → ℝ} (hg : Integrable g μ) (hgm : Measurable g)
    (hzero : ∀ s, MeasurableSet[invSigma T] s → ∫ z in s, g z ∂μ = 0)
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ z ∂μ, BddAbove (range fun n => birkhoffSum T (g - fun _ => a) n z) := by
  let u := g - fun _ => a
  let s := {z | ¬ BddAbove (range fun n => birkhoffSum T u n z)}
  have hum : Measurable u := hgm.sub measurable_const
  have hs : MeasurableSet[invSigma T] s := by
    refine measurableSet_invSigma.mpr ⟨?_, ?_⟩
    · exact (measurableSet_bddAbove_range (f := birkhoffSum T u)
        (fun _ => measurable_birkhoffSum hT.measurable hum)).compl
    · ext z
      exact not_congr (bddAbove_shift_iff T u z)
  have hsub : s ⊆ {z | 0 < birkhoffSumSup T u z} := by
    intro z hz
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp hz 0
    change 0 < birkhoffSumSup T u z
    rw [birkhoffSumSup, lt_iSup_iff]
    exact ⟨n, EReal.coe_pos.mpr hn⟩
  have hTs := hT.restrict_preimage hs.1
  rw [hs.2] at hTs
  have hu : Integrable u (μ.restrict s) := hg.restrict.sub (integrable_const a)
  have h := setIntegral_birkhoffSumSup_nonneg _ hTs hu
  rw [Measure.restrict_restrict' hs.1, inter_eq_self_of_subset_right hsub] at h
  unfold u at h
  rw [integral_sub' hg.restrict (integrable_const a), hzero s hs, setIntegral_const,
    smul_eq_mul] at h
  apply ae_iff.mpr
  change μ s = 0
  apply (measureReal_eq_zero_iff (measure_ne_top μ s)).mp
  by_contra hne
  exact (mul_pos (measureReal_nonneg.lt_of_ne' hne) ha).not_ge (sub_nonneg.mp h)

private lemma ae_average_lt (hT : MeasurePreserving T μ μ)
    {g : Z → ℝ} (hg : Integrable g μ) (hgm : Measurable g)
    (hzero : ∀ s, MeasurableSet[invSigma T] s → ∫ z in s, g z ∂μ = 0) :
    ∀ᵐ z ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, birkhoffSum T g n z / (n : ℝ) < ε := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ =>
    ae_bddAbove_centered hT hg hgm hzero (a := 1 / ((k : ℝ) + 1)) (by positivity)] with z hz
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC⟩ := bddAbove_def.mp (hz k)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds (sub_pos.mpr hk))]
    with n hn hCn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := forall_mem_range.mp hC n
  rw [birkhoffSum_sub_apply, birkhoffSum_const, Pi.smul_apply, nsmul_eq_mul] at h
  rw [div_lt_iff₀ hn']
  linarith only [h, (div_lt_iff₀ hn').mp hCn]

private lemma ae_average_zero (hT : MeasurePreserving T μ μ)
    {g : Z → ℝ} (hg : Integrable g μ) (hgm : Measurable g)
    (hzero : ∀ s, MeasurableSet[invSigma T] s → ∫ z in s, g z ∂μ = 0) :
    ∀ᵐ z ∂μ, Tendsto (fun n : ℕ => birkhoffSum T g n z / (n : ℝ)) atTop (𝓝 0) := by
  have hneg : ∀ s, MeasurableSet[invSigma T] s → ∫ z in s, (-g) z ∂μ = 0 := by
    intro s hs
    simp only [Pi.neg_apply, integral_neg, hzero s hs, neg_zero]
  filter_upwards [ae_average_lt hT hg hgm hzero, ae_average_lt hT hg.neg hgm.neg hneg]
    with z hpos hneg'
  refine tendsto_order.mpr ⟨fun a ha => ?_, hpos⟩
  filter_upwards [hneg' (-a) (neg_pos.mpr ha)] with n hn
  rwa [birkhoffSum_neg_apply, neg_div, neg_lt_neg_iff] at hn

/-- Birkhoff's theorem for an integrable real observable, starting at time one. -/
theorem birkhoff_ae (hT : MeasurePreserving T μ μ) {f : Z → ℝ} (hf : Integrable f μ) :
    ∀ᵐ z ∂μ, Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f (T^[n] z)) / (N : ℝ))
      atTop (𝓝 ((μ[f | invSigma T]) z)) := by
  let u := hf.aemeasurable.mk f
  let c := μ[f | invSigma T]
  have heu : f =ᵐ[μ] u := hf.aemeasurable.ae_eq_mk
  have hu : Integrable u μ := hf.congr heu
  have hc : Integrable c μ := integrable_condExp
  have hcm : Measurable[invSigma T] c := stronglyMeasurable_condExp.measurable
  have hct : c ∘ T = c := MeasurableSpace.comp_eq_of_measurable_invariants hcm
  have hgm : Measurable (u - c) :=
    hf.aemeasurable.measurable_mk.sub (hcm.mono (invSigma_le T) le_rfl)
  have hzero : ∀ s, MeasurableSet[invSigma T] s → ∫ z in s, (u - c) z ∂μ = 0 := by
    intro s hs
    rw [integral_sub' hu.restrict hc.restrict, sub_eq_zero]
    exact (integral_congr_ae (ae_restrict_of_ae heu.symm)).trans
      (setIntegral_condExp (invSigma_le T) hf hs).symm
  have horbit : ∀ᵐ z ∂μ, ∀ n : ℕ, f (T^[n] z) = u (T^[n] z) :=
    ae_all_iff.mpr fun n => (hT.iterate n).quasiMeasurePreserving.ae heu
  filter_upwards [horbit, hT.quasiMeasurePreserving.ae
    (ae_average_zero hT (hu.sub hc) hgm hzero)] with z he hz
  have h := hz.add (tendsto_const_nhds (x := c z))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcz : c (T z) = c z := congrFun hct z
  rw [birkhoffSum_sub_apply, birkhoffSum_apply_of_comp_eq hct, hcz, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hN', sub_add_cancel, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.add_comm 1 n]
  exact (he (n + 1)).symm

/-- Complex Birkhoff averages converge to the complex conditional expectation. -/
theorem birkhoff_ae_complex (hT : MeasurePreserving T μ μ) {f : Z → ℂ} (hf : Integrable f μ) :
    ∀ᵐ z ∂μ, Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f (T^[n] z)) / (N : ℂ))
      atTop (𝓝 ((μ[f | invSigma T]) z)) := by
  filter_upwards [birkhoff_ae hT (Complex.reCLM.integrable_comp hf),
    birkhoff_ae hT (Complex.imCLM.integrable_comp hf),
    Complex.reCLM.comp_condExp_comm (m := invSigma T) hf,
    Complex.imCLM.comp_condExp_comm (m := invSigma T) hf] with z hr hi er ei
  simp only [Function.comp_def] at er ei
  rw [← er] at hr
  rw [← ei] at hi
  have h := hr.ofReal.add (hi.ofReal.mul_const Complex.I)
  simpa only [Complex.reCLM_apply, Complex.imCLM_apply,
    ← Complex.re_sum, ← Complex.im_sum, ← Complex.div_ofReal_re, ← Complex.div_ofReal_im,
    Complex.re_add_im, Complex.ofReal_natCast] using h

end ST
