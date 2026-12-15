import STLagData

/-! A capped exponential test. The local quadratic penalty is paid on the
observed pair rather than its conditional second moment. -/

open MeasureTheory Finset Real
noncomputable section
namespace ST.Lag

/-- `b` is the allowed drift and `x` a signed observation in `[-1,1]`. -/
def gain (t b x : ℝ) := t*x - 2*(t*x)^2 - t*b

def test (M z : ℝ) := min (exp z) M

def bet (M t b z : ℝ) := if exp z ≤ M then exp z * exp (-(t*b)) * t else 0

lemma bet_nn {t : ℝ} (ht : 0 ≤ t) (M b z : ℝ) : 0 ≤ bet M t b z := by
  unfold bet
  split <;> positivity

lemma bet_le {M t b : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hb : 0 ≤ b) (z : ℝ) :
    bet M t b z ≤ M := by
  unfold bet
  split
  next h =>
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hb))
    exact (mul_le_of_le_one_right (by positivity) ht1).trans
      ((mul_le_of_le_one_right (exp_pos _).le hh).trans h)
  exact hM

lemma bet_meas (M t b : ℝ) : Measurable (bet M t b) := by
  unfold bet
  exact Measurable.ite (measurableSet_le Real.measurable_exp measurable_const)
    ((Real.measurable_exp.mul_const _).mul_const _) measurable_const

private lemma exp_quad {x : ℝ} (hx : -(1/2) ≤ x) : exp (x - 2*x^2) ≤ 1+x := by
  have hp : 0 < 1+x := by linarith
  apply (Real.le_log_iff_exp_le hp).mp
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, ← one_div, div_le_iff₀ hp]
  linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2*x by linarith)]

lemma test_step {x t : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (M b z : ℝ) :
    test M (gain t b x + z) ≤ test M z + bet M t b z * (x-b) := by
  unfold test bet
  split
  next h =>
    rw [min_eq_left h]
    refine (min_le_left _ _).trans ?_
    have ht0 : -(1/2) ≤ t*x := by
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht
      linarith
    have h1 := mul_le_mul_of_nonneg_right (exp_quad ht0) (show 0 ≤ exp (-(t*b)) * exp z by positivity)
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*b))
      (show 0 ≤ exp (-(t*b)) * exp z by positivity)
    rw [add_mul, ← mul_assoc (exp (t*b))] at h2
    have he : exp (t*b) * exp (-(t*b)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [he] at h2
    rw [gain, sub_eq_add_neg (t*x - _), exp_add, exp_add]
    linarith only [h1, h2]
  next h =>
    rw [min_eq_right (le_of_not_ge h), zero_mul, add_zero]
    exact min_le_right _ _

variable (D : Data)

def stake (N : ℕ) := (size D N)⁻¹

def score (N h : ℕ) (s : ℝ) (A : Finset ℕ) (y : ℝ) :=
  ∑ i ∈ A, gain (stake D N) (bias D N h) (s * pair D h i y)

variable {D} {N h : ℕ} {s : ℝ} {A : Finset ℕ}

lemma stake_pos (hd : Ready D N) : 0 < stake D N := inv_pos.mpr (by linarith [hd.hsize])

lemma stake_le (hd : Ready D N) : stake D N ≤ 1/2 := by
  rw [stake, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hd.hsize

lemma score_meas (hd : Ready D N) (ha : A ⊆ window N h) (s : ℝ) :
    Measurable (score D N h s A) := by
  unfold score gain
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  have hf := pair_meas D h (hd.hN.trans (mem_Ico.mp (ha hi)).1)
  fun_prop

lemma test_int (hd : Ready D N) (ha : A ⊆ window N h) (s : ℝ) :
    Integrable (fun y => test (cap N) (score D N h s A y)) P := by
  refine bounded_int ((score_meas hd ha s).exp.min measurable_const) (M := cap N) fun y => ?_
  change |min _ _| ≤ _
  rw [abs_of_nonneg (le_min (exp_pos _).le (by unfold cap; positivity))]
  exact min_le_right _ _

end ST.Lag
