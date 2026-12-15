import STEndpoint
import STSelectedCounts

/-! Deterministic pointwise convergence for the increasing enumeration of a selector. -/

open Finset Filter MeasureTheory Topology
open scoped ENNReal

namespace ST

variable {a γ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hγ : 0 < γ)
  (X : ℕ → ℝ) (hx : ∀ n, X n = 0 ∨ X n = 1)
  (hmult : ∀ᶠ M : ℕ in atTop, ∀ θ : ℝ,
    ‖∑ n ∈ Icc 1 M, ((X n - (n : ℝ) ^ (-a) : ℝ) : ℂ) *
      (Real.fourierChar ((n : ℝ) * θ) : ℂ)‖ ≤ (M : ℝ) ^ (1 - a - γ))
  (endpoint : Prop) (hlag : endpoint → ShellBounds a X)

include ha ha1 hγ hx hmult

theorem selectedTimes_spec :
    StrictMono (selectedTimes X) ∧ Set.range (selectedTimes X) = {n | 1 ≤ n ∧ X n = 1} := by
  have hinf := selected_infinite ha ha1 hγ hx hmult
  obtain ⟨hb, hr, -⟩ := enum_prefixes hinf (fun _ hn => hn.1)
  exact ⟨hb, hr⟩

include hlag

/-- Real averages with the fixed zero-based enumeration `selectedTimes X`. -/
theorem selected_ae_real_nth {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] (T : Z → Z) (hT : MeasurePreserving T μ μ)
    (p : ℝ≥0∞) (hp : 1 < p ∨ (p = 1 ∧ endpoint)) (f : Z → ℝ) (hf : MemLp f p μ) :
    ∀ᵐ z ∂μ, Tendsto
      (fun K : ℕ => (∑ k ∈ range K, f (T^[selectedTimes X k] z)) / (K : ℝ))
      atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z)) := by
  have hprefix : ∀ᵐ z ∂μ, Tendsto (fun M : ℕ =>
      (∑ n ∈ Icc 1 M, X n * f (T^[n] z)) / Transfer.mass a M)
      atTop (𝓝 ((μ[f | invSigma T]) z)) := by
    rcases hp with hp | ⟨rfl, he⟩
    · exact good_ae hT ha ha1 hγ X hx hmult f hp hf
    · exact endpoint_ae hT ha ha1 hγ X hx hmult (hlag he) f (hf.integrable le_rfl)
  have hinf := selected_infinite ha ha1 hγ hx hmult
  have hratio := selected_mass_ratio ha hγ (X := X) hmult
  filter_upwards [hprefix] with z hz
  exact selected_of_prefix ha hx hinf hratio (fun n => f (T^[n] z)) hz

/-- Complex averages use the same enumeration, with conditional expectation
commuting with the real and imaginary coordinate maps. -/
theorem selected_ae_nth {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] (T : Z → Z) (hT : MeasurePreserving T μ μ)
    (p : ℝ≥0∞) (hp : 1 < p ∨ (p = 1 ∧ endpoint)) (f : Z → ℂ) (hf : MemLp f p μ) :
    ∀ᵐ z ∂μ, Tendsto
      (fun K : ℕ => (∑ k ∈ range K, f (T^[selectedTimes X k] z)) / (K : ℂ))
      atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z)) := by
  have hfi := hf.integrable (hp.elim (fun h => h.le) (fun h => h.1.ge))
  have hreal := selected_ae_real_nth ha ha1 hγ X hx hmult endpoint hlag μ T hT p hp
  filter_upwards [hreal _ (Complex.reCLM.comp_memLp' hf),
    hreal _ (Complex.imCLM.comp_memLp' hf),
    Complex.reCLM.comp_condExp_comm (m := MeasurableSpace.invariants T) hfi,
    Complex.imCLM.comp_condExp_comm (m := MeasurableSpace.invariants T) hfi] with z hr hi er ei
  rw [← er] at hr
  rw [← ei] at hi
  have h := hr.ofReal.add (hi.ofReal.mul_const Complex.I)
  simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ← Complex.re_sum, ← Complex.im_sum, ← Complex.div_ofReal_re, ← Complex.div_ofReal_im,
    Complex.re_add_im, Complex.ofReal_natCast] using h

/-- The real pointwise conclusion, with the enumeration chosen before the system. -/
theorem selected_ae_real :
    ∃ b : ℕ → ℕ, StrictMono b ∧ Set.range b = {n | 1 ≤ n ∧ X n = 1} ∧
      ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] (T : Z → Z),
        MeasurePreserving T μ μ → ∀ p : ℝ≥0∞, (1 < p ∨ (p = 1 ∧ endpoint)) →
        ∀ f : Z → ℝ, MemLp f p μ → ∀ᵐ z ∂μ, Tendsto
          (fun K : ℕ => (∑ k ∈ range K, f (T^[b k] z)) / (K : ℝ))
          atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z)) := by
  obtain ⟨hb, hr⟩ := selectedTimes_spec ha ha1 hγ X hx hmult
  exact ⟨selectedTimes X, hb, hr, fun μ =>
    selected_ae_real_nth ha ha1 hγ X hx hmult endpoint hlag μ⟩

/-- Universal pointwise convergence of the first `K` hits. The endpoint hypothesis
is used only for `p = 1`. -/
theorem selected_ae :
    ∃ b : ℕ → ℕ, StrictMono b ∧ Set.range b = {n | 1 ≤ n ∧ X n = 1} ∧
      ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] (T : Z → Z),
        MeasurePreserving T μ μ → ∀ p : ℝ≥0∞, (1 < p ∨ (p = 1 ∧ endpoint)) →
        ∀ f : Z → ℂ, MemLp f p μ → ∀ᵐ z ∂μ, Tendsto
          (fun K : ℕ => (∑ k ∈ range K, f (T^[b k] z)) / (K : ℂ))
          atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z)) := by
  obtain ⟨hb, hr⟩ := selectedTimes_spec ha ha1 hγ X hx hmult
  exact ⟨selectedTimes X, hb, hr, fun μ =>
    selected_ae_nth ha ha1 hγ X hx hmult endpoint hlag μ⟩

end ST
