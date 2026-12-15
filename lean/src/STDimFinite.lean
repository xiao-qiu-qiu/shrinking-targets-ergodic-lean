import STDimSummable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The subcritical case of the shrinking-target dimension theorem. -/

open Filter MeasureTheory
open scoped Classical

namespace ST

/-- Below the critical dimension, a one-point measure bound suffices for almost
sure finiteness. Only the tail of the sequence needs to satisfy this bound. -/
theorem ae_finite_inter_of_limsup_logCount_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Λ : Ω → Set ℕ) {A : Set ℕ} {a C : ℝ}
    (hd : limsup (logCount A) atTop < a)
    (hμ : ∀ᶠ n : ℕ in atTop, μ.real {y | n ∈ Λ y} ≤ C * (n : ℝ) ^ (-a)) :
    ∀ᵐ y ∂μ, (Λ y ∩ A).Finite := by
  let E (n : ℕ) := {y | n ∈ Λ y ∩ A}
  have hs : Summable (fun n => μ.real (E n)) := by
    refine ((summable_of_limsup_logCount_lt hd).mul_left C).of_norm_bounded_eventually_nat ?_
    filter_upwards [hμ] with n hn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    by_cases hA : n ∈ A
    · simpa [E, hA] using hn
    · simp [E, hA]
  refine ae_finite_setOfPred_mem (μ := μ) (s := E) ?_
  have ht : ENNReal.ofReal (∑' n, μ.real (E n)) = ∑' n, μ (E n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact tsum_congr fun n => ofReal_measureReal (measure_ne_top μ (E n))
  rw [← ht]
  exact ENNReal.ofReal_ne_top

end ST
