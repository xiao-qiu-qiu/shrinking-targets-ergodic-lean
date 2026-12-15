import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-! Upper mass dimension and convergence of the corresponding Dirichlet series. -/

open Filter Finset
open scoped Classical

noncomputable section
namespace ST

/-- The count starts at 1. The extra 1 inside the logarithm allows empty prefixes. -/
def logCount (A : Set ℕ) (M : ℕ) : ℝ :=
  Real.log (1 + (((Finset.Icc 1 M).filter (· ∈ A)).card : ℝ)) / Real.log (M : ℝ)

theorem logCount_nonneg (A : Set ℕ) (M : ℕ) : 0 ≤ logCount A M :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    (Real.log_natCast_nonneg M)

theorem logCount_le_iff {A : Set ℕ} {M : ℕ} {d : ℝ} (hM : 1 < M) :
    logCount A M ≤ d ↔ 1 + (((Icc 1 M).filter (· ∈ A)).card : ℝ) ≤ (M : ℝ) ^ d := by
  have h : 1 < (M : ℝ) := by exact_mod_cast hM
  rw [logCount, div_le_iff₀ (Real.log_pos h),
    Real.le_rpow_iff_log_le (by positivity) (by positivity)]

theorem isBoundedUnder_logCount (A : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (logCount A) := by
  refine isBoundedUnder_of_eventually_le (a := 2) ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  apply (logCount_le_iff hM).mpr
  have hcard : ((Icc 1 M).filter (· ∈ A)).card ≤ M := by
    simpa [Nat.card_Icc] using card_filter_le (Icc 1 M) (· ∈ A)
  have hc : (((Icc 1 M).filter (· ∈ A)).card : ℝ) ≤ M := by exact_mod_cast hcard
  have h : (2 : ℝ) ≤ M := by exact_mod_cast hM
  rw [Real.rpow_two]
  nlinarith

theorem limsup_logCount_nonneg (A : Set ℕ) : 0 ≤ limsup (logCount A) atTop := by
  refine le_limsup_of_le (isBoundedUnder_logCount A) fun b hb => ?_
  obtain ⟨M, hM⟩ := hb.exists
  exact (logCount_nonneg A M).trans hM

private theorem strictMonoOn_countRank (A : Set ℕ) :
    StrictMonoOn (fun n : ℕ => 1 + ((Icc 1 n).filter (· ∈ A)).card) A := by
  intro m _ n hn hmn
  apply Nat.add_lt_add_left
  apply card_lt_card
  refine ⟨filter_subset_filter _ (Icc_subset_Icc_right hmn.le), fun h => ?_⟩
  have hmem : n ∈ (Icc 1 n).filter (· ∈ A) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_lt_of_lt hmn, le_rfl⟩, hn⟩
  exact hmn.not_ge (mem_Icc.mp (mem_filter.mp (h hmem)).1).2

/-- Rank the elements of `A` by their prefix counts. For an intermediate exponent
`b`, the rank is eventually at most `n ^ b`, so the series is bounded on the tail
by a subseries of the convergent p-series with exponent `a / b`. -/
theorem summable_of_limsup_logCount_lt {A : Set ℕ} {a : ℝ}
    (hd : limsup (logCount A) atTop < a) :
    Summable (fun n : ℕ => if n ∈ A then (n : ℝ) ^ (-a) else 0) := by
  obtain ⟨b, hdb, hba⟩ := exists_between hd
  have hb := (limsup_logCount_nonneg A).trans_lt hdb
  have hp : -a / b < -1 := (div_lt_iff₀ hb).mpr (by linarith)
  let rank (n : ℕ) := 1 + ((Icc 1 n).filter (· ∈ A)).card
  have hinj : Function.Injective (fun n : A => rank n) := by
    intro m n h
    exact Subtype.ext ((strictMonoOn_countRank A).injOn m.property n.property h)
  have hs : Summable (A.indicator (fun n => (rank n : ℝ) ^ (-a / b))) :=
    summable_subtype_iff_indicator.mp ((Real.summable_nat_rpow.mpr hp).comp_injective hinj)
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop 1,
    eventually_lt_of_limsup_lt hdb (isBoundedUnder_logCount A)] with n hn h
  rw [Set.indicator_apply]
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity)]
    have hr : (rank n : ℝ) ≤ (n : ℝ) ^ b := by
      simpa only [rank, Nat.cast_add, Nat.cast_one] using (logCount_le_iff hn).mp h.le
    have hpos : 0 < (rank n : ℝ) := by unfold rank; positivity
    calc
      (n : ℝ) ^ (-a) = ((n : ℝ) ^ b) ^ (-a / b) := by
        rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hb.ne']
      _ ≤ (rank n : ℝ) ^ (-a / b) :=
        Real.rpow_le_rpow_of_nonpos hpos hr (by linarith)
  · simp

end ST
