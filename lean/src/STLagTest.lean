import STLagPair
import STLagExp

/-! Iteration of the exponential test on a separated set of pairs. -/

open MeasureTheory Finset
noncomputable section
namespace ST.Lag

variable {D : Data} {N h i : ℕ} {s : ℝ} {A : Finset ℕ}

lemma bet_past (hd : Ready D N) (ha : A ⊆ window N h)
    (hgap : ∀ m ∈ A, m + step D N ≤ i) (s : ℝ) :
    Past D N (i+h) (fun y => bet (cap N) (stake D N) (bias D N h) (score D N h s A y)) := by
  refine ⟨(bet_meas _ _ _).comp (score_meas hd ha s), fun _ => bet_nn (stake_pos hd).le _ _ _,
    fun _ => bet_le (cap_nn _) (stake_pos hd).le ((stake_le hd).trans (by norm_num))
      (bias_nn D hd.hN h) _, ?_⟩
  intro y z he
  apply congrArg (bet (cap N) (stake D N) (bias D N h))
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := window_mem (ha hm)
  have hmi := hgap m hm
  have e1 := he m (mem_filter.mpr ⟨hm1, by omega⟩)
  have e2 := he (m+h) (mem_filter.mpr ⟨hm2, by omega⟩)
  simp only [pair, W, e1, e2]

lemma test_insert (hd : Ready D N) (ha : A ⊆ window N h) (hi : i ∈ window N h)
    (hne : i ∉ A) (hgap : ∀ m ∈ A, m + step D N ≤ i) (hs : |s| ≤ 1) :
    (∫ y, test (cap N) (score D N h s (insert i A) y) ∂P) ≤
      (∫ y, test (cap N) (score D N h s A y) ∂P) + 1 / (N : ℝ) := by
  let F (y : ℝ) := bet (cap N) (stake D N) (bias D N h) (score D N h s A y)
  have hp : Past D N (i+h) F := bet_past hd ha hgap s
  have hi1 := hd.hN.trans (mem_Ico.mp hi).1
  have hv : Integrable (fun y => F y * (s * pair D h i y)) P := by
    refine bounded_int (hp.meas.mul (measurable_const.mul (pair_meas D h hi1)))
      (M := cap N) fun y => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (signed_abs hs (pair_abs D h hi1 y))).trans
      (hp.abs_le _)
  have hb := hp.int.mul_const (bias D N h)
  have hsub : Integrable (fun y => F y * (s * pair D h i y) - F y * bias D N h) P := hv.sub hb
  have hin : insert i A ⊆ window N h := insert_subset hi ha
  calc
    _ ≤ ∫ y, test (cap N) (score D N h s A y) +
        (F y * (s * pair D h i y) - F y * bias D N h) ∂P := by
      refine integral_mono (test_int hd hin s) ((test_int hd ha s).add hsub) fun y => ?_
      change test _ _ ≤ test _ _ + (F y * _ - F y * _)
      rw [← mul_sub, score, sum_insert hne]
      exact test_step (signed_abs hs (pair_abs D h hi1 y)) (stake_pos hd).le (stake_le hd) _ _ _
    _ ≤ _ := by
      rw [integral_add (test_int hd ha s) hsub, integral_sub hv hb, integral_mul_const]
      linarith only [hp.pair_bound hd hi hs]

/-- Each innovation costs at most `1/N` in expected capped wealth. -/
lemma test_sum (hd : Ready D N) (ha : A ⊆ window N h)
    (hgap : ∀ i ∈ A, ∀ j ∈ A, i < j → i + step D N ≤ j) (hs : |s| ≤ 1) :
    (∫ y, test (cap N) (score D N h s A y) ∂P) ≤ 1 + A.card / (N : ℝ) := by
  induction A using Finset.induction_on_max with
  | empty => simp [score, test]
  | insert i A hlt ih =>
    have he : i ∉ A := fun hi => (lt_irrefl _) (hlt i hi)
    obtain ⟨hi, ha'⟩ := insert_subset_iff.mp ha
    have ht := test_insert hd ha' hi he (fun m hm =>
      hgap m (mem_insert_of_mem hm) i (mem_insert_self _ _) (hlt m hm)) hs
    have hi' := ih ha' (fun m hm n hn => hgap m (mem_insert_of_mem hm) n (mem_insert_of_mem hn))
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, add_div, ← add_assoc]
    exact ht.trans (add_le_add_left hi' _)

lemma cap_pos {N : ℕ} (hN : 1 ≤ N) : 0 < cap N := by unfold cap; positivity

/-- Uniform tail bound for one colour and one sign. -/
lemma tail_bound (hd : Ready D N) (ha : A ⊆ window N h)
    (hgap : ∀ i ∈ A, ∀ j ∈ A, i < j → i + step D N ≤ j) (hs : |s| ≤ 1) :
    P.real {y | size D N ≤ score D N h s A y} ≤ 2 / cap N := by
  let f (y : ℝ) := test (cap N) (score D N h s A y)
  have hnn : 0 ≤ᵐ[P] f := ae_of_all _ fun _ => le_min (Real.exp_pos _).le (cap_nn N)
  have hsub : {y | size D N ≤ score D N h s A y} ⊆ {y | cap N ≤ f y} := by
    intro y hy
    exact le_min ((Real.log_le_iff_le_exp (cap_pos hd.hN)).mp (hd.hlog.trans hy)) le_rfl
  rw [le_div_iff₀ (cap_pos hd.hN), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (cap_nn _)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg hnn (test_int hd ha s) (cap N)).trans ?_
  refine (test_sum hd ha hgap hs).trans ?_
  have hc : (A.card : ℝ) ≤ N := by exact_mod_cast (card_le_card ha).trans (window_card N h)
  have hN : 0 < (N : ℝ) := by exact_mod_cast hd.hN
  linarith only [(div_le_one hN).mpr hc]

end ST.Lag
