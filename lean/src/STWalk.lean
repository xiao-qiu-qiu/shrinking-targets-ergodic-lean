import STWalkArithmetic
import STWalkTrace

/-! Near resonances with the square-root Fourier weight. -/

open Finset Filter
noncomputable section
namespace ST
open Walk

private lemma walk_trace_le {B : Finset ℕ} {u : ℕ → ℝ} {N p : ℕ} {T : ℝ} {G : Graph}
    (hG : G.Valid B u N T p) (hN : 2 ≤ N) (hm : B.card ≤ N) (hT : 0 < T)
    (hu : ∀ i ∈ B, T * (N : ℝ) ^ (41 * p + 1) ≤ u i)
    (hτ : (∑ v ∈ Icc 1 (N ^ (40 * p)),
      (v.divisors.card : ℝ) ^ (2 * p) * (v : ℝ)⁻¹) ≤ (N : ℝ) ^ 3) :
    (∑ i ∈ B, G.kernel i i) ≤ (N : ℝ) ^ 4 := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlarge (i : ℕ) (hi : i ∈ B) : T * (N : ℝ) ^ (41 * p) < u i := by
    refine lt_of_lt_of_le ?_ (hu i hi)
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (by positivity) hN'
  calc
    _ ≤ ∑ _i ∈ B, (N : ℝ) ^ 3 :=
      sum_le_sum fun i hi => (hG.diagonal hT hi (hlarge i hi)).trans hτ
    _ = (B.card : ℝ) * (N : ℝ) ^ 3 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (N : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
    _ = _ := by ring

/-- Uniform finite near-resonance estimate. Each ordered pair `(h,k)` is an
individual label, including all multiples of a common reduced ratio. -/
theorem near_walk_bound (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (B : Finset ℕ) (u : ℕ → ℝ) (T : ℝ),
      B.card ≤ N → 0 < T → (∀ i ∈ B, T * (N : ℝ) ^ A ≤ u i) →
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 2 * T < |u i - u j|) →
      (∑ i ∈ B, ∑ j ∈ B, ∑ h ∈ Finset.Icc 1 (N ^ 40), ∑ k ∈ Finset.Icc 1 (N ^ 40),
        if |(h : ℝ) * u i - (k : ℝ) * u j| ≤ T then
          1 / (Real.sqrt h * Real.sqrt k) else 0) ≤ B.card * (N : ℝ) ^ ε := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (4 / ε) (by norm_num : (1 : ℝ) < 2)
  let p : ℕ := 2 ^ r * 2
  have hp : 0 < p := by unfold p; positivity
  have hexp : (4 : ℝ) ≤ ε * p := by
    unfold p
    push_cast
    linarith [(div_lt_iff₀ he).mp hr]
  refine ⟨41 * p + 1, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    divisor_moment (40 * p) (2 * p) (by positivity) (by positivity)] with N hN hτ
  intro B u T hm hT hu hgap
  have hG := edges_valid hN hT hgap
  have hF : ((edges u N T).iter B (r + 1)).Valid B u N T p := by
    simpa only [pow_succ, p] using hG.iter hN hT (r + 1)
  have htr := walk_trace_le hF hN hm hT hu hτ
  have hpow : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ ε) ^ p := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_natCast (N : ℝ) 4]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by simpa using hexp)
  have hmass : (edges u N T).mass B ≤ B.card * (N : ℝ) ^ ε := by
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    rw [mul_pow]
    exact (Graph.trace_bound B (edges_symm u N T) hG.mass_nonneg r).trans
      (mul_le_mul_of_nonneg_left (htr.trans hpow) (by positivity))
  simpa only [Graph.mass, Graph.kernel, edges, sum_product, cost] using hmass

end ST
