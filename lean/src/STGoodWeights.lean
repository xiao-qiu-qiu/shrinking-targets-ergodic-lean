import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power weights, partial summation, and interpolation of nonnegative prefixes. -/

open Finset Filter Topology

noncomputable section
namespace ST.Transfer

def mass (a : ℝ) (M : ℕ) : ℝ := ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-a)

variable {a : ℝ} {M : ℕ}

lemma mass_nonneg (a : ℝ) (M : ℕ) : 0 ≤ mass a M :=
  sum_nonneg fun _ _ => by positivity

private lemma mass_ge_last (ha : 0 < a) {L : ℕ} (h : M ≤ L) :
    (M : ℝ) * (L : ℝ) ^ (-a) ≤ mass a M := by
  calc
    _ = ∑ _ ∈ Icc 1 M, (L : ℝ) ^ (-a) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn₁)
        (Nat.cast_le.mpr (hn₂.trans h)) (neg_nonpos.mpr ha.le)

lemma mass_lower (ha : 0 < a) (hM : 0 < M) : (M : ℝ) ^ (1 - a) ≤ mass a M := by
  rw [sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.mpr hM), Real.rpow_one]
  exact mass_ge_last ha le_rfl

lemma mass_pos (ha : 0 < a) (hM : 0 < M) : 0 < mass a M :=
  (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _).trans_le (mass_lower ha hM)

lemma tendsto_mass (ha : 0 < a) (ha1 : a < 1) : Tendsto (mass a) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_gt_atTop 0).mono fun _ hn => mass_lower ha hn)
    ((tendsto_rpow_atTop (sub_pos.mpr ha1)).comp tendsto_natCast_atTop_atTop)

lemma monotone_div_mass (ha : 0 < a) : Monotone fun M : ℕ => (M : ℝ) / mass a M := by
  apply monotone_nat_of_le_succ
  intro M
  by_cases hM : M = 0
  · rw [hM, Nat.cast_zero, zero_div]
    exact div_nonneg (by positivity) (mass_nonneg ..)
  have h := mass_ge_last ha (Nat.le_succ M)
  rw [div_le_div_iff₀ (mass_pos ha (Nat.pos_of_ne_zero hM)) (mass_pos ha (Nat.succ_pos M))]
  have e : mass a (M + 1) = mass a M + ((M + 1 : ℕ) : ℝ) ^ (-a) :=
    sum_Icc_succ_top (by omega) _
  rw [e, Nat.cast_add, Nat.cast_one]
  push_cast at h
  linarith only [h]

/-- A uniform upper bound for ordinary partial sums is preserved by weighting
with the decreasing sequence `n ^ (-a)` whose first term is one. -/
private lemma weighted_prefix_le (ha : 0 < a) (u : ℕ → ℝ) {C : ℝ}
    (hC : ∀ M, ∑ n ∈ Icc 1 M, u n ≤ C) (M : ℕ) :
    ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-a) * u n ≤ C := by
  have aux (k : ℕ) : ∑ n ∈ Icc 1 k, (n : ℝ) ^ (-a) * u n ≤
      C + ((k + 1 : ℕ) : ℝ) ^ (-a) * ((∑ n ∈ Icc 1 k, u n) - C) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hw : ((k + 1 + 1 : ℕ) : ℝ) ^ (-a) ≤ ((k + 1 : ℕ) : ℝ) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr (by omega))
          (neg_nonpos.mpr ha.le)
      have h := mul_le_mul_of_nonpos_right hw (sub_nonpos.mpr (hC (k + 1)))
      rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)] at h
      rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      linarith only [ih, h]
  exact (aux M).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hC M))))

private lemma weighted_eventually_lt (ha : 0 < a) (ha1 : a < 1)
    {u : ℕ → ℝ} {l : ℝ}
    (hu : Tendsto (fun M : ℕ => (∑ n ∈ Icc 1 M, u n) / (M : ℝ)) atTop (𝓝 l))
    {b : ℝ} (hb : l < b) :
    ∀ᶠ M : ℕ in atTop, (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-a) * u n) / mass a M < b := by
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  have hbounded : IsBoundedUnder (· ≤ ·) atTop
      (fun M : ℕ => ∑ n ∈ Icc 1 M, (u n - c)) := by
    apply isBoundedUnder_of_eventually_le (a := 0)
    filter_upwards [hu.eventually_lt_const hc, eventually_gt_atTop (0 : ℕ)] with M h hM
    have h' := (div_lt_iff₀ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)).mp h
    simpa [sum_sub_distrib, nsmul_eq_mul, mul_comm] using sub_nonpos.mpr h'.le
  obtain ⟨C, hC⟩ := bddAbove_def.mp hbounded.bddAbove_range
  have ht : Tendsto (fun M => C / mass a M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_mass ha ha1)
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr hcb),
    eventually_gt_atTop (0 : ℕ)] with M h hM
  have h' := weighted_prefix_le ha (fun n => u n - c) (Set.forall_mem_range.mp hC) M
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h'
  rw [div_lt_iff₀ (mass_pos ha hM)] at h ⊢
  unfold mass at h ⊢
  linarith only [h, h']

theorem weighted_tendsto (ha : 0 < a) (ha1 : a < 1) {u : ℕ → ℝ} {l : ℝ}
    (hu : Tendsto (fun M : ℕ => (∑ n ∈ Icc 1 M, u n) / (M : ℝ)) atTop (𝓝 l)) :
    Tendsto (fun M : ℕ => (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-a) * u n) / mass a M)
      atTop (𝓝 l) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun _ hb => weighted_eventually_lt ha ha1 hu hb⟩
  have hneg : Tendsto (fun M : ℕ => (∑ n ∈ Icc 1 M, -u n) / (M : ℝ)) atTop (𝓝 (-l)) := by
    simpa only [sum_neg_distrib, neg_div] using hu.neg
  simpa only [mul_neg, sum_neg_distrib, neg_div, neg_lt_neg_iff] using
    weighted_eventually_lt ha ha1 (u := fun n => -u n) hneg (neg_lt_neg hb)

private lemma power_ratio (q : ℕ) :
    Tendsto (fun k : ℕ => (((k + 1) ^ q : ℕ) : ℝ) / ((k ^ q : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).pow q
  rw [add_zero, one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (k : ℝ) ≠ 0 := by positivity
  push_cast
  rw [← div_pow, add_div, div_self hk']

/-- The growth of `M / mass a M` converts the interpolation to ordinary
monotone prefixes divided by the index. -/
theorem tendsto_of_powers (ha : 0 < a) {q : ℕ} (hq : q ≠ 0) {u : ℕ → ℝ}
    (hu : Monotone u) (hu0 : ∀ M, 0 ≤ u M) {l : ℝ}
    (ht : Tendsto (fun k : ℕ => u (k ^ q) / mass a (k ^ q)) atTop (𝓝 l)) :
    Tendsto (fun M : ℕ => u M / mass a M) atTop (𝓝 l) := by
  let v (M : ℕ) := u M * ((M : ℝ) / mass a M)
  have hm : Monotone v := fun i j h => mul_le_mul (hu h) (monotone_div_mass ha h)
    (div_nonneg (by positivity) (mass_nonneg ..)) (hu0 j)
  have e : (fun M : ℕ => v M / (M : ℝ)) =ᶠ[atTop] (fun M => u M / mass a M) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    dsimp only [v]
    rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ (by positivity)]
  refine (tendsto_div_of_monotone_of_exists_subseq_tendsto_div v l hm ?_).congr' e
  intro b hb
  have htop : Tendsto (fun k : ℕ => k ^ q) atTop atTop := tendsto_pow_atTop hq
  refine ⟨_, ?_, htop, ht.congr' (htop.eventually e.symm)⟩
  filter_upwards [(power_ratio q).eventually_lt_const hb, htop.eventually_gt_atTop 0]
    with k h hk
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < ((k ^ q : ℕ) : ℝ))).mp h).le

end ST.Transfer
