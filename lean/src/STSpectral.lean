import STSpectralFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform square-integral estimates for positive-frequency smoothed sums. -/

noncomputable section
open MeasureTheory Finset Filter
namespace ST

private lemma spectral_const_le {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

/-- Uniform first moment of coefficients with a harmonic envelope. -/
theorem amp_sum_bound (L : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ → ℂ,
      (∀ h ∈ Finset.Icc 1 (N ^ 40), ‖b h‖ ≤ (L : ℝ) / h) →
      ∑ h ∈ Finset.Icc 1 (N ^ 40), ‖b h‖ ≤ (N : ℝ) ^ ε := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos he
  filter_upwards [eventually_ge_atTop 1,
    spectral_const_le hδ ((L : ℝ) * (1 + 40 / δ))] with N hN hlarge
  intro b hb
  have hn : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hh := harmonic_le_one_add_log (N ^ 40)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Nat.cast_pow, Real.log_pow] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast, Nat.cast_ofNat] at hh
  calc
    _ ≤ ∑ h ∈ Icc 1 (N ^ 40), (L : ℝ) / h := sum_le_sum hb
    _ = (L : ℝ) * ∑ h ∈ Icc 1 (N ^ 40), (h : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, mul_sum]
    _ ≤ (L : ℝ) * (1 + 40 * Real.log N) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ ≤ (L : ℝ) * ((N : ℝ) ^ δ + 40 * ((N : ℝ) ^ δ / δ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_rpow hn hδ.le)
        (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hp.le hδ) (by norm_num)))
        (Nat.cast_nonneg _)
    _ = (L : ℝ) * (1 + 40 / δ) * (N : ℝ) ^ δ := by ring
    _ ≤ (N : ℝ) ^ δ * (N : ℝ) ^ δ := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hp, show δ + δ = ε from add_halves ε]

private lemma spectral_powers {n m L a δ : ℝ} (hn : 0 < n) (hm : 0 ≤ m) (hmn : m ≤ n)
    (hL : L + 1 ≤ n ^ δ) :
    n ^ (-a) * L * (m * n ^ (3 * δ)) + (m * n ^ δ) ^ 2 * n ^ (-1 - a + δ) ≤
      m * n ^ (-a + 4 * δ) := by
  have hfar : (m * n ^ δ) ^ 2 * n ^ (-1 - a + δ) ≤ m * n ^ (-a + 3 * δ) := by
    calc
      _ = m * (m * (n ^ δ * n ^ δ * n ^ (-1 - a + δ))) := by ring
      _ ≤ m * (n * (n ^ δ * n ^ δ * n ^ (-1 - a + δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmn (by positivity)) hm
      _ = _ := by
        rw [← Real.rpow_add hn, ← Real.rpow_add hn,
          show -a + 3 * δ = 1 + (δ + δ + (-1 - a + δ)) by ring,
          Real.rpow_add hn 1, Real.rpow_one]
  calc
    _ ≤ n ^ (-a) * L * (m * n ^ (3 * δ)) + m * n ^ (-a + 3 * δ) := add_le_add le_rfl hfar
    _ = (L + 1) * (m * n ^ (-a + 3 * δ)) := by rw [Real.rpow_add hn]; ring
    _ ≤ n ^ δ * (m * n ^ (-a + 3 * δ)) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hn, show δ + (-a + 3 * δ) = -a + 4 * δ by ring]

/-- Square-integral bound uniform in the block, frequencies, probability
measure, and coefficients. The near cutoff exponent depends only on `ε`. -/
theorem spectral_bound (a : ℝ) (L : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (B : Finset ℕ) (u : ℕ → ℝ) (T : ℝ)
      (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℕ → ℕ → ℂ),
      B.card ≤ N → 0 < T → (∀ i ∈ B, T * (N : ℝ) ^ A ≤ u i) →
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 2 * T < |u i - u j|) →
      (∀ t : ℝ, T < |t| → ‖∫ y, e (t * y) ∂ν‖ ≤ (N : ℝ) ^ (-1 - a + ε / 4)) →
      (∀ i ∈ B, ∀ h ∈ Finset.Icc 1 (N ^ 40),
        ‖b i h‖ ≤ (N : ℝ) ^ (-a) ∧ ‖b i h‖ ≤ (L : ℝ) / h) →
      (∫ y, ‖∑ i ∈ B, ∑ h ∈ Finset.Icc 1 (N ^ 40),
        b i h * e ((h : ℝ) * (u i * y))‖ ^ 2 ∂ν) ≤ B.card * (N : ℝ) ^ (-a + ε) := by
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hwalk⟩ := near_walk_bound (3 * δ) (by positivity)
  refine ⟨A, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hwalk, amp_sum_bound L δ hδ,
    spectral_const_le hδ ((L : ℝ) + 1)] with N hN hnear hamp hL
  intro B u T ν _ b hm hT hu hgap hdec hb
  let s := B ×ˢ Icc 1 (N ^ 40)
  let c (x : ℕ × ℕ) := b x.1 x.2
  let w (x : ℕ × ℕ) := (x.2 : ℝ) * u x.1
  have hcoeff (x : ℕ × ℕ) (hx : x ∈ s) :
      ‖c x‖ ≤ (N : ℝ) ^ (-a) ∧ ‖c x‖ ≤ (L : ℝ) / x.2 := by
    obtain ⟨hi, hh⟩ := mem_product.mp hx
    exact hb _ hi _ hh
  have hsum : (∑ x ∈ s, ‖c x‖) ≤ B.card * (N : ℝ) ^ δ := by
    unfold s
    rw [sum_product]
    calc
      _ ≤ ∑ _i ∈ B, (N : ℝ) ^ δ :=
        sum_le_sum fun i hi => hamp (b i) fun h hh => (hb i hi h hh).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hgraph : (∑ x ∈ s, ∑ z ∈ s, if |w x - w z| ≤ T then
      1 / (Real.sqrt x.2 * Real.sqrt z.2) else 0) ≤ B.card * (N : ℝ) ^ (3 * δ) := by
    simp only [s, sum_product, w]
    refine le_trans (le_of_eq ?_) (hnear B u T hm hT hu hgap)
    exact sum_congr rfl fun i _ => sum_comm
  have hs := Spectral.split s c w Prod.snd (by positivity : 0 ≤ (N : ℝ) ^ (-a))
    (Nat.cast_nonneg L) (by positivity : 0 ≤ (N : ℝ) ^ (-1 - a + ε / 4)) hdec hcoeff
  have hbound := spectral_powers (a := a) (Nat.cast_pos.mpr hN)
    (Nat.cast_nonneg B.card) (Nat.cast_le.mpr hm) hL
  rw [show 4 * δ = ε by unfold δ; ring] at hbound
  refine le_trans ?_ hbound
  have hsplit := hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left hgraph (by positivity))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsum 2) (by positivity)))
  simpa only [s, c, w, sum_product, mul_assoc] using hsplit

end ST
