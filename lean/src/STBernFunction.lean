import STBernShift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-! A single integrable observable for all generations. We first sum in `ℝ≥0∞`,
then pass to `ℝ` on a conull set where every forward translate is finite. -/

open MeasureTheory Finset
open scoped ENNReal

noncomputable section
namespace ST.Bern

variable (A B : ℕ → ℕ)

private def spike (g j : ℕ) : Ω → ℝ≥0∞ :=
  {z : Ω | z (g, j) = true}.indicator (fun _ => ENNReal.ofReal ((g : ℝ) * A g))

private def level (g : ℕ) (z : Ω) : ℝ≥0∞ :=
  ∑ j ∈ Icc 1 (2 * B g), spike A g j z

private def total (z : Ω) : ℝ≥0∞ := ∑' g, level A B g z

/-- The spikes at generation `g` have height `g * A g` and width `2 * B g`. -/
def f (z : Ω) : ℝ := (total A B z).toReal

theorem f_nonneg (z : Ω) : 0 ≤ f A B z := ENNReal.toReal_nonneg

private theorem measurable_coord (g j : ℕ) :
    MeasurableSet {z : Ω | z (g, j) = true} :=
  measurableSet_eq_fun (measurable_pi_apply _) measurable_const

private theorem measurable_spike (g j : ℕ) : Measurable (spike A g j) :=
  measurable_const.indicator (measurable_coord g j)

private theorem measurable_level (g : ℕ) : Measurable (level A B g) :=
  Finset.measurable_fun_sum _ fun j _ => measurable_spike A g j

private theorem measurable_total : Measurable (total A B) :=
  Measurable.tsum (measurable_level A B)

theorem measurable_f : Measurable (f A B) := (measurable_total A B).ennreal_toReal

private theorem lintegral_spike (g j : ℕ) :
    ∫⁻ z, spike A g j z ∂μ A B =
      ENNReal.ofReal ((g : ℝ) * A g * (p A B g : ℝ)) := by
  unfold spike
  rw [lintegral_indicator_const (measurable_coord g j),
    ENNReal.ofReal_mul (show 0 ≤ (g : ℝ) * A g by positivity),
    ← prob_coord A B g j, ofReal_measureReal (measure_ne_top _ _)]

variable {A B} (hA : ∀ g, 0 < A g) (hB : ∀ g, 0 < B g)
include hA hB

private theorem lintegral_level (g : ℕ) :
    ∫⁻ z, level A B g z ∂μ A B =
      ENNReal.ofReal (2 * ((g : ℝ) * (4⁻¹ : ℝ) ^ g)) := by
  unfold level
  rw [lintegral_finsetSum _ (fun j _ => measurable_spike A g j)]
  simp only [lintegral_spike, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have ha : 0 < (A g : ℝ) := by exact_mod_cast hA g
  have hb : 0 < (B g : ℝ) := by exact_mod_cast hB g
  rw [p_eq, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, inv_pow]
  push_cast
  field_simp

private theorem lintegral_total_ne_top : ∫⁻ z, total A B z ∂μ A B ≠ ∞ := by
  have hs : Summable (fun g : ℕ => 2 * ((g : ℝ) * (4⁻¹ : ℝ) ^ g)) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (4⁻¹ : ℝ)) (by norm_num)).mul_left 2
  unfold total
  rw [lintegral_tsum (fun g => (measurable_level A B g).aemeasurable)]
  simp only [lintegral_level hA hB]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem integrable_f : Integrable (f A B) (μ A B) :=
  integrable_toReal_of_lintegral_ne_top (measurable_total A B).aemeasurable
    (lintegral_total_ne_top hA hB)

/-- A one in the second half of the window serves every time in the first half.
The conull set here is independent of the later choice of active cells. -/
theorem ae_spike_window :
    ∀ᵐ z ∂μ A B, ∀ g i k : ℕ, k < B g → z (g, ↑(i + B g + k : ℕ)) = true →
      ∀ n ∈ Ico i (i + B g), (g : ℝ) * A g ≤ f A B (T^[n] z) := by
  have hfinite : ∀ᵐ z ∂μ A B, ∀ n : ℕ, total A B (T^[n] z) < ∞ := by
    refine ae_all_iff.mpr fun n => ?_
    exact ((measurePreserving_T A B).iterate n).quasiMeasurePreserving.ae
      (ae_lt_top (measurable_total A B) (lintegral_total_ne_top hA hB))
  filter_upwards [hfinite] with z hz
  intro g i k hk hone n hn
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
  let j := i + B g + k - n
  have hj : j ∈ Icc 1 (2 * B g) := mem_Icc.mpr (by unfold j; omega)
  have hread : (T^[n] z) (g, j) = true := by
    rw [iterate_T, show (j : ℤ) + n = ↑(i + B g + k : ℕ) by unfold j; omega]
    exact hone
  unfold f
  rw [← ENNReal.toReal_ofReal (show 0 ≤ (g : ℝ) * A g by positivity)]
  apply ENNReal.toReal_mono (hz n).ne
  calc
    ENNReal.ofReal ((g : ℝ) * A g) = spike A g j (T^[n] z) := by
      unfold spike
      rw [Set.indicator_of_mem (show T^[n] z ∈ {w : Ω | w (g, j) = true} from hread)]
    _ ≤ level A B g (T^[n] z) :=
      single_le_sum_of_canonicallyOrdered (f := fun r => spike A g r (T^[n] z)) hj
    _ ≤ total A B (T^[n] z) := le_tsum (fun r => level A B r (T^[n] z)) g

end ST.Bern
