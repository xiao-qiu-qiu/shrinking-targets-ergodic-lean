import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-! From pointwise convergence of sampled ergodic averages to convergence in `Lᵖ`. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace ST

variable {Z E : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {T : Z → Z} [NormedAddCommGroup E]

/-- The same cutoff controls every sample, since the entire truncated
function is pulled back by a measure-preserving map. -/
private lemma samples_uniformIntegrable (hT : MeasurePreserving T μ μ) (b : ℕ → ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ⊤) {f : Z → E} (hf : MemLp f p μ) :
    UniformIntegrable (fun k => f ∘ T^[b k]) p μ := by
  refine uniformIntegrable_of hp hfin (fun k =>
    (hf.comp_measurePreserving (hT.iterate (b k))).aestronglyMeasurable) ?_
  intro ε hε
  have hconst := uniformIntegrable_const (ι := ℕ) hp hfin hf
  obtain ⟨C, hC⟩ := hconst.spec (zero_lt_one.trans_le hp).ne' hfin hε
  have htail : AEStronglyMeasurable ({z | C ≤ ‖f z‖₊}.indicator f) μ :=
    hf.aestronglyMeasurable.indicator₀
      (nullMeasurableSet_le aemeasurable_const hf.aestronglyMeasurable.nnNorm.aemeasurable)
  refine ⟨C, fun k => ?_⟩
  exact (eLpNorm_comp_measurePreserving htail (hT.iterate (b k))).le.trans (hC 0)

/-- For any sampling sequence and any Banach-valued observable in `Lᵖ`,
almost-everywhere convergence to the invariant conditional expectation
implies `Lᵖ` convergence for `1 ≤ p < ∞`. -/
theorem norm_of_ae [NormedSpace ℝ E] [CompleteSpace E]
    (hT : MeasurePreserving T μ μ) (b : ℕ → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ⊤)
    (f : Z → E) (hf : MemLp f p μ)
    (hae : ∀ᵐ z ∂μ, Tendsto (fun K : ℕ =>
      (K : ℝ)⁻¹ • (∑ k ∈ Finset.range K, f (T^[b k] z)))
      atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z))) :
    Tendsto (fun K : ℕ => eLpNorm (fun z =>
      (K : ℝ)⁻¹ • (∑ k ∈ Finset.range K, f (T^[b k] z)) -
        (μ[f | MeasurableSpace.invariants T]) z) p μ) atTop (𝓝 0) := by
  have havg : UniformIntegrable (fun (K : ℕ) z =>
      (K : ℝ)⁻¹ • (∑ k ∈ Finset.range K, f (T^[b k] z))) p μ := by
    convert! uniformIntegrable_average hp (samples_uniformIntegrable hT b hp hfin hf) using 1
    funext K z
    simp only [Pi.smul_apply, Finset.sum_apply, Function.comp_apply]
  exact tendsto_Lp_finite_of_tendsto_ae hp hfin havg.aestronglyMeasurable
    (hf.condExp hp) havg.unifIntegrable hae

end ST
