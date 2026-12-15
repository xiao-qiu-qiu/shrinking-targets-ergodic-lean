import STBlockCostMoment
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Almost sure bounds for the block square cost, smoothing error, and
centered shell count in the multiplier argument. -/

open Filter Finset MeasureTheory

namespace ST

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private lemma cost_dyadic_top : Tendsto (fun r : ℕ => (2 : ℕ) ^ r) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

/-- Markov on `N = 2^r` gives a summable exceptional probability whenever
there is a strict gap between the moment and threshold exponents. -/
private lemma ae_dyadic_cost {F : ℕ → ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hn : ∀ N y, 0 ≤ F N y)
    (hm : ∀ᶠ N : ℕ in atTop, Integrable (F N) ν ∧ (∫ y, F N y ∂ν) ≤ (N : ℝ) ^ p) :
    ∀ᵐ y ∂ν, ∀ᶠ r : ℕ in atTop, F (2 ^ r) y ≤ (↑(2 ^ r : ℕ) : ℝ) ^ q := by
  let E (r : ℕ) := {y | (↑(2 ^ r : ℕ) : ℝ) ^ q ≤ F (2 ^ r) y}
  have hsum : Summable (fun r => ν.real (E r)) := by
    have hratio : (2 : ℝ) ^ (p - q) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hpq)
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by positivity) hratio) ?_
    filter_upwards [cost_dyadic_top.eventually hm] with r hr
    have hp : 0 < (↑(2 ^ r : ℕ) : ℝ) := by positivity
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν (hn (2 ^ r))) hr.1
      ((↑(2 ^ r : ℕ) : ℝ) ^ q)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    calc
      ν.real (E r) ≤ (↑(2 ^ r : ℕ) : ℝ) ^ p / (↑(2 ^ r : ℕ) : ℝ) ^ q := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hmarkov.trans hr.2
      _ = ((2 : ℝ) ^ (p - q)) ^ r := by
        rw [← Real.rpow_sub hp]
        push_cast
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
          Real.rpow_mul_natCast (by norm_num)]
  have hbc : (∑' r, ν (E r)) ≠ ⊤ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] using
      hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hbc] with y hy
  filter_upwards [hy] with r hr
  exact (lt_of_not_ge hr).le

theorem cost_ae {a δ c b γ : ℝ} {u : ℕ → ℝ} {L : ℕ} {S : ℕ → Set Tor}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (ha : 0 < a) (ha1 : a < 1)
    (hg : Gaps δ c u) (hs : Targets a L S) (hd : Decay a δ ν)
    (hb : δ < b) (hγ : 0 < γ) (hγa : 16 * γ ≤ 1 - a) (hγb : 16 * γ ≤ 1 - b) :
    ∀ᵐ y ∂ν, ∀ᶠ r : ℕ in atTop,
      let N : ℕ := 2 ^ r
      let m : ℕ := ⌈(N : ℝ) ^ b⌉₊
      (∑ j ∈ range (2 * N), (∑ n ∈ block N m j, sm N u S n y) ^ 2) ≤
        (N : ℝ) ^ (2 * (1 - a) - 8 * γ) ∧
      (∑ n ∈ Ico N (2 * N), |hit u S n y - sm N u S n y|) ≤ (N : ℝ) ^ (1 - a - γ) ∧
      |∑ n ∈ Ico N (2 * N), (hit u S n y - (n : ℝ) ^ (-a))| ≤ (N : ℝ) ^ (1 - a - γ) := by
  have hc := ae_dyadic_cost (ν := ν)
    (F := fun N => BlockCost.centered a N ⌈(N : ℝ) ^ b⌉₊ u S)
    (show 1 - a + γ < 1 - a + 2 * γ by linarith)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ((BlockCost.centered_moment ha ha1 hg hs hd hγ).mono fun _ h => h _)
  have he := ae_dyadic_cost (ν := ν)
    (F := fun N y => ∑ n ∈ Ico N (2 * N), |hit u S n y - sm N u S n y|)
    (show -a + γ < 1 - a - γ by linarith)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (BlockCost.error_moment ha ha1 hg hs hd hγ)
  have hh := ae_dyadic_cost (ν := ν)
    (F := fun N y => (∑ n ∈ Ico N (2 * N), (hit u S n y - (n : ℝ) ^ (-a))) ^ 2)
    (show 1 - a + γ < (1 - a - γ) + (1 - a - γ) by linarith)
    (fun _ _ => sq_nonneg _) (BlockCost.hit_moment ha ha1 hg hs hd hγ)
  filter_upwards [hc, he, hh] with y hcy hey hhy
  filter_upwards [hcy, hey, hhy, cost_dyadic_top.eventually (eventually_power hγ 6)]
    with r hcr her hhr h6
  refine ⟨BlockCost.raw_le ha (hg.nonneg.trans_lt hb) hγ hγa hγb Nat.one_le_two_pow h6 y hcr,
    her, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, sq ((↑(2 ^ r : ℕ) : ℝ) ^ (1 - a - γ)), ← Real.rpow_add (by positivity)]
  exact hhr

end ST
