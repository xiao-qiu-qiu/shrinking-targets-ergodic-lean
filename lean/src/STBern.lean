import STBernFunction
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Detection of active cells by the fixed Bernoulli observable.
With `A g * 2 ^ (3 * g)` cells, the failure probabilities are summable. -/

open Filter MeasureTheory Finset
open scoped ENNReal

noncomputable section
namespace ST.Bern

/-- The `b` coordinates reserved for a cell starting at `i` are `[i+b,i+2b)`. -/
private def coords (g b : ℕ) (C : Finset ℕ) : Finset (ℕ × ℤ) :=
  (C ×ˢ range b).image fun q => (g, ↑(q.1 + b + q.2 : ℕ))

private theorem card_coords (g b : ℕ) (C : Finset ℕ)
    (hsep : ∀ i ∈ C, ∀ j ∈ C, i < j → i + b ≤ j) :
    (coords g b C).card = C.card * b := by
  unfold coords
  rw [card_image_of_injOn, card_product, card_range]
  rintro ⟨i, k⟩ hi ⟨j, l⟩ hj heq
  obtain ⟨hi, hk⟩ := mem_product.mp hi
  obtain ⟨hj, hl⟩ := mem_product.mp hj
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  have h : i + b + k = j + b + l := Int.ofNat_inj.mp (congrArg Prod.snd heq)
  rcases lt_trichotomy i j with hij | hij | hji
  · have := hsep i hi j hj hij
    omega
  · exact Prod.ext hij (show k = l by omega)
  · have := hsep j hj i hi hji
    omega

private def failure (g b : ℕ) (C : Finset ℕ) : Set Ω :=
  Set.pi (coords g b C : Set (ℕ × ℤ)) (fun _ => {false})

private theorem exists_coord {g b : ℕ} {C : Finset ℕ} {z : Ω}
    (hz : z ∉ failure g b C) :
    ∃ i ∈ C, ∃ k < b, z (g, ↑(i + b + k : ℕ)) = true := by
  by_contra h
  apply hz
  refine Set.mem_pi.mpr fun q hq => ?_
  obtain ⟨⟨i, k⟩, hik, rfl⟩ := mem_image.mp hq
  obtain ⟨hi, hk⟩ := mem_product.mp hik
  have hfalse : z (g, ↑(i + b + k : ℕ)) ≠ true :=
    fun htrue => h ⟨i, hi, k, mem_range.mp hk, htrue⟩
  simpa using hfalse

variable {A B : ℕ → ℕ}

private theorem measure_failure (A B : ℕ → ℕ) (g : ℕ) (C : Finset ℕ)
    (hsep : ∀ i ∈ C, ∀ j ∈ C, i < j → i + B g ≤ j) :
    (μ A B).real (failure g (B g) C) =
      (1 - (p A B g : ℝ)) ^ (C.card * B g) := by
  unfold failure μ
  rw [measureReal_def, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  calc
    _ = ∏ _i ∈ coords g (B g) C, (1 - (p A B g : ℝ)) := by
      refine prod_congr rfl fun i hi => ?_
      obtain ⟨q, _, rfl⟩ := mem_image.mp hi
      exact prob_false A B g
    _ = _ := by rw [prod_const, card_coords g (B g) C hsep]

/-- Bernoulli's inequality gives a geometric bound without estimating exponentials. -/
private theorem zero_run_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {g N : ℕ}
    (hN : (2 : ℝ) ^ g ≤ N * x) :
    (1 - x) ^ N ≤ (2⁻¹ : ℝ) ^ g := by
  have hpow : (2 : ℝ) ^ g ≤ (1 + x) ^ N :=
    hN.trans ((le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith) N))
  rw [inv_pow, ← one_div, le_div_iff₀' (by positivity)]
  calc
    _ ≤ (1 + x) ^ N * (1 - x) ^ N :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg (sub_nonneg.mpr hx') _)
    _ = ((1 + x) * (1 - x)) ^ N := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hx')) (by nlinarith)

variable (hA : ∀ g, 0 < A g) (hB : ∀ g, 0 < B g)
include hA hB

private theorem measure_failure_le (g : ℕ) (C : Finset ℕ)
    (hcard : (A g : ℝ) * 2 ^ (3 * g) ≤ C.card)
    (hsep : ∀ i ∈ C, ∀ j ∈ C, i < j → i + B g ≤ j) :
    (μ A B).real (failure g (B g) C) ≤ (2⁻¹ : ℝ) ^ g := by
  rw [measure_failure A B g C hsep]
  apply zero_run_le (p A B g).property.1 (p A B g).property.2
  have ha : 0 < (A g : ℝ) := by exact_mod_cast hA g
  have hb : 0 < (B g : ℝ) := by exact_mod_cast hB g
  rw [p_eq, Nat.cast_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = ((A g : ℝ) * 2 ^ (3 * g)) * B g := by
      rw [show 3 * g = g + 2 * g by omega, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hb.le

/-- For each prescribed sequence of active cells, almost every point detects
an entire cell in every sufficiently large generation. -/
theorem ae_spikes (C : ℕ → Finset ℕ)
    (hC : ∀ᶠ g : ℕ in atTop, (A g : ℝ) * 2 ^ (3 * g) ≤ (C g).card ∧
      ∀ i ∈ C g, ∀ j ∈ C g, i < j → i + B g ≤ j) :
    ∀ᵐ z ∂μ A B, ∀ᶠ g : ℕ in atTop, ∃ i ∈ C g,
      ∀ n ∈ Ico i (i + B g), (g : ℝ) * A g ≤ f A B (T^[n] z) := by
  let E (g : ℕ) := failure g (B g) (C g)
  have hs : Summable (fun g => (μ A B).real (E g)) := by
    refine (summable_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).of_norm_bounded_eventually_nat ?_
    filter_upwards [hC] with g hg
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measure_failure_le hA hB g (C g) hg.1 hg.2
  have hsum : ∑' g, μ A B (E g) ≠ ∞ := by
    have he : ENNReal.ofReal (∑' g, (μ A B).real (E g)) = ∑' g, μ A B (E g) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
      exact tsum_congr fun g => ofReal_measureReal (measure_ne_top _ (E g))
    rw [← he]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_spike_window hA hB, ae_eventually_notMem hsum] with z hw hz
  filter_upwards [hz] with g hg
  obtain ⟨i, hi, k, hk, hone⟩ := exists_coord hg
  exact ⟨i, hi, hw g i k hk hone⟩

end ST.Bern
