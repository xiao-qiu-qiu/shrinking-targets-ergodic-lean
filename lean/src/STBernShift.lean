import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! The two-sided Bernoulli shift for the counterexample. The first coordinate
indexes generations and the second coordinate is time. -/

open MeasureTheory ProbabilityTheory

noncomputable section
namespace ST.Bern

abbrev Ω := (ℕ × ℤ) → Bool

variable (A B : ℕ → ℕ)

def p (g : ℕ) : unitInterval :=
  ⟨((A g * B g * 2 ^ (2 * g) : ℕ) : ℝ)⁻¹, by positivity, Nat.cast_inv_le_one _⟩

theorem p_eq (g : ℕ) :
    (p A B g : ℝ) = ((A g : ℝ) * B g * 2 ^ (2 * g))⁻¹ := by
  simp [p]

abbrev ν (g : ℕ) : Measure Bool := bernoulliMeasure true false (p A B g)

abbrev μ : Measure Ω := Measure.infinitePi (fun i : ℕ × ℤ => ν A B i.1)

theorem prob_true (g : ℕ) : (ν A B g).real {true} = (p A B g : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)

theorem prob_false (g : ℕ) : (ν A B g).real {false} = 1 - (p A B g : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl

theorem prob_coord (g : ℕ) (j : ℤ) :
    (μ A B).real {z | z (g, j) = true} = (p A B g : ℝ) := by
  have h := measurePreserving_eval_infinitePi (fun i : ℕ × ℤ => ν A B i.1) (g, j)
  exact (h.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet).trans
    (prob_true A B g)

/-- Forward time reads the coordinate one place to the right. -/
def T (z : Ω) (i : ℕ × ℤ) : Bool := z (i.1, i.2 + 1)

theorem iterate_T (n : ℕ) (z : Ω) (g : ℕ) (j : ℤ) :
    (T^[n] z) (g, j) = z (g, j + n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [T, add_assoc]

theorem measurePreserving_T : MeasurePreserving T (μ A B) (μ A B) := by
  let shift (i : ℕ × ℤ) := (i.1, i.2 + 1)
  have hinj : Function.Injective shift := by
    rintro ⟨g, j⟩ ⟨g', j'⟩ h
    simpa [shift] using h
  exact ⟨Measurable.of_eval fun i => measurable_pi_apply (shift i),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun i : ℕ × ℤ => ν A B i.1) hinj⟩

end ST.Bern
