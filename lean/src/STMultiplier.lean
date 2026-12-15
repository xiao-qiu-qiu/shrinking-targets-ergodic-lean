import STGridEvent
import STGrid
import STBlockCost
import STBandDecay
import STBandMeasure

/-! Almost-sure cancellation of the selector on all prefixes and phases. -/

noncomputable section
open MeasureTheory Finset Filter

namespace ST

variable {a b γ δ c : ℝ} {u : ℕ → ℝ} {L : ℕ} {S : ℕ → Set Tor}

private lemma shell_count_of_error {X : ℕ → ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hz : ∀ᶠ r : ℕ in atTop, let N : ℕ := 2^r
      |∑ n ∈ Ico N (2*N), (X n - (n:ℝ)^(-a))| ≤ (N:ℝ)^(1-a-γ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, let N : ℕ := 2^r
      (∑ n ∈ Ico N (2*N), X n) ≤ C * (N:ℝ)^(1-a) := by
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp hz
  let K (r : ℕ) : ℝ := (∑ n ∈ Ico (2^r) (2*2^r), X n) / ((2^r:ℕ):ℝ)^(1-a)
  let D := ∑ r ∈ range r₀, |K r|
  have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨D+2, by positivity, fun r => ?_⟩
  let N : ℕ := 2^r
  have hN : (0:ℝ) < N := by unfold N; positivity
  have hN1 : (1:ℝ) ≤ N := Nat.one_le_cast.mpr Nat.one_le_two_pow
  by_cases hr : r < r₀
  · apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)^(1-a))).mp
    have h : |K r| ≤ D :=
      single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (mem_range.mpr hr)
    exact (le_abs_self (K r)).trans (h.trans (le_add_of_nonneg_right (by norm_num)))
  have h := hr₀ r (le_of_not_gt hr)
  change |∑ n ∈ Ico N (2*N), (X n - (n:ℝ)^(-a))| ≤ (N:ℝ)^(1-a-γ) at h
  rw [sum_sub_distrib] at h
  have h1 : (N:ℝ)^(1-a-γ) ≤ (N:ℝ)^(1-a) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hw : (∑ n ∈ Ico N (2*N), (n:ℝ)^(-a)) ≤ (N:ℝ)^(1-a) := by
    calc
      _ ≤ ∑ _n ∈ Ico N (2*N), (N:ℝ)^(-a) := sum_le_sum fun n hn =>
        Real.rpow_le_rpow_of_nonpos hN (Nat.cast_le.mpr (mem_Ico.mp hn).1) (by linarith)
      _ = _ := by
        rw [sum_const, Nat.card_Ico, show 2*N-N = N by omega, nsmul_eq_mul,
          sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]
  refine le_trans (b := 2 * (N:ℝ)^(1-a)) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (by positivity))
  linarith only [(abs_le.mp h).2, h1, hw]

theorem multiplier_ae (ha : 0 < a) (ha1 : a < 1) (hg : Gaps δ c u) (hs : Targets a L S) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ y ∂volume.restrict (Set.Icc (0:ℝ) 1),
      (∀ᶠ M : ℕ in atTop, ∀ θ : ℝ,
        ‖∑ n ∈ Icc 1 M, ((hit u S n y - (n:ℝ)^(-a) : ℝ):ℂ) *
          (Real.fourierChar ((n:ℝ)*θ) : ℂ)‖ ≤ (M:ℝ)^(1-a-η)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, let N : ℕ := 2^r
        (∑ n ∈ Ico N (2*N), hit u S n y) ≤ C * (N:ℝ)^(1-a)) := by
  let b := (1+δ)/2
  have hb : δ < b := by unfold b; linarith [hg.lt]
  have hb1 : b < 1 := by unfold b; linarith [hg.lt]
  let γ := min (1-a) (1-b) / 16
  have hγ : 0 < γ := div_pos (lt_min (sub_pos.mpr ha1) (sub_pos.mpr hb1)) (by norm_num)
  have hγa : 16*γ ≤ 1-a := by unfold γ; linarith [min_le_left (1-a) (1-b)]
  have hγb : 16*γ ≤ 1-b := by unfold γ; linarith [min_le_right (1-a) (1-b)]
  obtain ⟨ν,hν,hf,hcover⟩ := band_measure
  have hd := band_decay ha hg.lt hf
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨γ/2, by positivity, hcover _ ?_⟩
  filter_upwards [cost_ae ha ha1 hg hs hd hb hγ hγa hγb, gridBad_ae a γ hg hb S hf]
    with y hcost hgrid
  have hz := hcost.mono fun r hr => hr.2.2
  refine ⟨grid_to_multiplier ha ha1 hγ (by linarith) (fun n => hit u S n y)
    (fun _ => bit_cases _ _) ?_ ?_, shell_count_of_error ha hγ hz⟩
  · filter_upwards [hcost,hgrid,ht.eventually (rate_large hγ)] with r hc hgood hl
    exact grid_good hs (by positivity) hγ hl hgood hc.1 hc.2.1
  · filter_upwards [hz] with r hr
    exact hr.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

end ST
