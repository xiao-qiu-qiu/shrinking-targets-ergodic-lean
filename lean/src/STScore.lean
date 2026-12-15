import STProduct

/-! A nonnegative product test for a whole colour. The cost is the
realized square mass of the blocks, common to every choice of weights. -/

noncomputable section
open Finset MeasureTheory Filter
namespace ST

def stake (N m : ℕ) (u : ℕ → ℝ) (S : ℕ → Set Tor) (w : ℕ → ℝ)
    (J : Finset ℕ) (y : ℝ) : ℝ :=
  Real.exp (-(∑ j ∈ J, ∑ i ∈ block N m j, w i * volume.real (S i))) * batch N m u S w J y

variable {N m : ℕ} {u : ℕ → ℝ} {S : ℕ → Set Tor} {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma stake_tail (hn : 0 < N) (S : ℕ → Set Tor)
    (hf : ∀ t : ℝ, 1 < |t| → (∫ y, e (t*y) ∂ν) = 0)
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {J : Finset ℕ} (hsep : Spaced N m u J) :
    ν.real {y | (N:ℝ)^8 ≤ stake N m u S w J y} ≤ 1 / (N:ℝ)^8 := by
  let q (j : ℕ) := ∑ i ∈ block N m j, w i * volume.real (S i)
  have hpos (y : ℝ) : 0 ≤ stake N m u S w J y := by
    apply mul_nonneg (Real.exp_pos _).le
    exact prod_nonneg fun j _ => add_nonneg zero_le_one (sum_nonneg fun i _ =>
      mul_nonneg (hw i) (sm_mem hn _ _ _ _).1)
  have hi : Integrable (stake N m u S w J) ν :=
    (int_batch hn u S w J).const_mul _
  have he : (∫ y, stake N m u S w J y ∂ν) ≤ 1 := by
    unfold stake
    rw [integral_const_mul, batch_mean hn S hf w hsep, Real.exp_neg, inv_mul_le_iff₀
      (Real.exp_pos _), mul_one, Real.exp_sum]
    refine prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (sum_nonneg fun i _ =>
      mul_nonneg (hw i) measureReal_nonneg)) ?_
    intro j _
    rw [add_comm]
    exact Real.add_one_le_exp (q j)
  apply (le_div_iff₀' (by positivity : 0 < (N:ℝ)^8)).mpr
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hpos) hi _).trans he

private lemma block_exp {x : ℝ} (hx : 0 ≤ x) : Real.exp (x-x^2) ≤ 1+x := by
  have hp : 0 < 1+x := by positivity
  rw [← Real.le_log_iff_exp_le hp]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have he : (1+x)⁻¹ ≤ 1 - (x-x^2) := by
    rw [← one_div, div_le_iff₀ hp]
    linarith [pow_nonneg hx 3]
  linarith

private lemma one_block {r : ℝ} (hr : 0 ≤ r) (hn : 0 < N)
    {w : ℕ → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 2) (B : Finset ℕ) (y : ℝ) :
    Real.exp (r * (∑ i ∈ B, w i * sm N u S i y) -
      4*r^2*(∑ i ∈ B, sm N u S i y)^2) ≤ factor N u S (fun i => r*w i) B y := by
  have h0 : 0 ≤ ∑ i ∈ B, w i * sm N u S i y :=
    sum_nonneg fun i _ => mul_nonneg (hw i).1 (sm_mem hn _ _ _ _).1
  have h2 : (∑ i ∈ B, w i * sm N u S i y) ≤ 2 * ∑ i ∈ B, sm N u S i y := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).2 (sm_mem hn _ _ _ _).1
  refine (Real.exp_le_exp.mpr (sub_le_sub le_rfl ?_)).trans
    ((block_exp (mul_nonneg hr h0)).trans_eq ?_)
  · rw [mul_pow]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h2 2) (sq_nonneg r)
    rw [mul_pow] at h
    linarith only [h]
  · simp only [factor, mul_sum, mul_assoc]

lemma stake_lower {r : ℝ} (hr : 0 ≤ r) (hn : 0 < N)
    {w : ℕ → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 2) (J : Finset ℕ) (y : ℝ) :
    Real.exp (r * (∑ j ∈ J, ∑ i ∈ block N m j, w i * (sm N u S i y - volume.real (S i))) -
      4*r^2*(∑ j ∈ J, (∑ i ∈ block N m j, sm N u S i y)^2)) ≤
        stake N m u S (fun i => r*w i) J y := by
  let Z j := ∑ i ∈ block N m j, w i * sm N u S i y
  let W j := ∑ i ∈ block N m j, r*w i * volume.real (S i)
  let C j := (∑ i ∈ block N m j, sm N u S i y)^2
  have he : r * (∑ j ∈ J, ∑ i ∈ block N m j, w i * (sm N u S i y - volume.real (S i))) -
      4*r^2*(∑ j ∈ J, C j) =
      -(∑ j ∈ J, W j) + ∑ j ∈ J, (r * Z j - 4*r^2*C j) := by
    simp only [Z, W, mul_sub, sum_sub_distrib, mul_sum, mul_assoc]
    ring
  rw [he, Real.exp_add, Real.exp_sum J (fun j => r*Z j - 4*r^2*C j)]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => (Real.exp_pos _).le)
      (fun j _ => one_block hr hn hw (block N m j) y)) (Real.exp_pos _).le

def rate (a γ : ℝ) (N : ℕ) : ℝ := (N:ℝ) ^ (-(1-a) + 2*γ)

lemma rate_large {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, 8*Real.log N + 4 ≤ (N:ℝ)^γ := by
  have hh := half_pos hγ
  filter_upwards [eventually_ge_atTop 1, eventually_power hh (8/(γ/2)+4)] with N hn h
  have hp : (0:ℝ) < N := by positivity
  have h1 := Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast hn) hh.le
  have h2 := Real.log_le_rpow_div hp.le hh
  calc
    _ ≤ (8/(γ/2)+4) * (N:ℝ)^(γ/2) := by
      rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
      linarith
    _ ≤ (N:ℝ)^(γ/2) * (N:ℝ)^(γ/2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add hp, add_halves]

theorem score_colour {a γ : ℝ} {L : ℕ} (hs : Targets a L S)
    (hn : 0 < N) (hγ : 0 < γ) (hl : 8*Real.log N + 4 ≤ (N:ℝ)^γ)
    {w : ℕ → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 2) (k : ℕ) (y : ℝ)
    (hc : (∑ j ∈ range (2*N), (∑ i ∈ block N m j, sm N u S i y)^2) ≤
        (N:ℝ)^(2*(1-a)-8*γ))
    (ht : stake N m u S (fun i => rate a γ N * w i) (paint N k) y < (N:ℝ)^8) :
    (∑ j ∈ paint N k, ∑ i ∈ block N m j, w i * (sm N u S i y - (i:ℝ)^(-a))) ≤
      (N:ℝ)^(1-a-γ) := by
  have hN : (0:ℝ) < N := by positivity
  have hr : 0 < rate a γ N := by unfold rate; positivity
  have ht' := (stake_lower hr.le hn hw (paint N k) y).trans_lt ht
  rw [← Real.lt_log_iff_exp_lt (by positivity : (0:ℝ)<(N:ℝ)^8), Real.log_pow,
    Nat.cast_ofNat] at ht'
  have he (j : ℕ) : (∑ i ∈ block N m j, w i * (sm N u S i y - volume.real (S i))) =
      ∑ i ∈ block N m j, w i * (sm N u S i y - (i:ℝ)^(-a)) :=
    sum_congr rfl fun i hi => by rw [hs.size i (hn.trans_le (mem_Ico.mp (block_sub _ _ _ hi)).1)]
  simp_rw [he] at ht'
  have hcost : 4 * rate a γ N ^ 2 * (∑ j ∈ paint N k, (∑ i ∈ block N m j, sm N u S i y)^2)
      ≤ 4 := by
    have hb := (sum_le_sum_of_subset_of_nonneg (show paint N k ⊆ range (2*N) from filter_subset _ _)
      (f := fun j => (∑ i ∈ block N m j, sm N u S i y)^2) (fun _ _ _ => sq_nonneg _)).trans hc
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * rate a γ N ^ 2)).trans ?_
    rw [rate, mul_assoc, ← Real.rpow_mul_natCast hN.le, ← Real.rpow_add hN]
    exact mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos
      (Nat.one_le_cast.mpr hn) (by push_cast; linarith))
  apply (mul_le_mul_iff_right₀ hr).mp
  have hpow : rate a γ N * (N:ℝ)^(1-a-γ) = (N:ℝ)^γ := by
    rw [rate, ← Real.rpow_add hN, show -(1-a)+2*γ+(1-a-γ) = γ by ring]
  rw [hpow]
  linarith only [ht', hl, hcost]

end ST
