import STLagAverage

/-! Deterministic data, and the scales on which a single lag is tested. -/

open MeasureTheory Finset Filter
noncomputable section
namespace ST.Lag

structure Data where
  a : ℝ
  ρ : ℝ
  u : ℕ → ℝ
  S : ℕ → Set Tor
  E : ℕ → Finset Tor
  L : ℕ
  ha : 0 < a
  ha2 : a < 1/2
  hr : 1 < ρ
  hu : ∀ n, 1 ≤ n → 0 < u n
  hg : ∀ n, 1 ≤ n → ρ ≤ u (n+1) / u n
  hm : ∀ n, 1 ≤ n → volume.real (S n) = (n : ℝ)^(-a)
  hc : ∀ n, 1 ≤ n → (E n).card ≤ L ∧ Cuts (S n) (E n)

def shell (N : ℕ) := Ico N (2*N)
def window (N h : ℕ) := Ico N (2*N-h)

lemma window_mem {n N h : ℕ} (hn : n ∈ window N h) :
    n ∈ shell N ∧ n+h ∈ shell N := by
  simp only [shell, window, mem_Ico] at hn ⊢
  omega

@[simp] lemma shell_card (N : ℕ) : (shell N).card = N := by
  rw [shell, Nat.card_Ico]
  omega

lemma window_card (N h : ℕ) : (window N h).card ≤ N :=
  (card_le_card (show window N h ⊆ shell N from fun _ hn => (window_mem hn).1)).trans
    (shell_card N).le

variable (D : Data)

def X (n : ℕ) := hit (D.S n) (D.u n)
def p (n : ℕ) := (n : ℝ) ^ (-D.a)
def W (n : ℕ) (y : ℝ) := X D n y - p D n
def pair (h n : ℕ) (y : ℝ) := W D n y * W D (n+h) y

def rate (h : ℕ) := D.ρ ^ (-(h : ℤ))
def bias (N h : ℕ) := p D N * (2*D.L * rate D h)

lemma rate_pos (h : ℕ) : 0 < rate D h := by
  have hr := zero_lt_one.trans D.hr
  unfold rate
  positivity

lemma p_pos {n : ℕ} (hn : 1 ≤ n) : 0 < p D n := by
  unfold p
  positivity

lemma p_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : p D j ≤ p D i :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hij) (neg_nonpos.mpr D.ha.le)

lemma p_le {n : ℕ} (hn : 1 ≤ n) : p D n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr D.ha.le)

lemma bias_nn {N : ℕ} (hn : 1 ≤ N) (h : ℕ) : 0 ≤ bias D N h :=
  mul_nonneg (p_pos D hn).le (mul_nonneg (by positivity) (rate_pos D h).le)

lemma X_nn (n : ℕ) (y : ℝ) : 0 ≤ X D n y := hit_nn _ _ _

lemma X_meas {n : ℕ} (hn : 1 ≤ n) : Measurable (X D n) :=
  hit_meas (D.hc n hn).2.measurable _

lemma W_abs {n : ℕ} (hn : 1 ≤ n) (y : ℝ) : |W D n y| ≤ 1 := by
  have h0 := X_nn D n y
  have h1 : X D n y ≤ 1 := (le_abs_self _).trans (hit_abs _ _ _)
  unfold W
  exact abs_le.mpr (by constructor <;> linarith [p_pos D hn, p_le D hn])

lemma pair_abs (h : ℕ) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) : |pair D h n y| ≤ 1 := by
  unfold pair
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (W_abs D (by omega : 1 ≤ n+h) y)).trans
    (W_abs D hn y)

lemma W_meas {n : ℕ} (hn : 1 ≤ n) : Measurable (W D n) := (X_meas D hn).sub_const _

lemma pair_meas (h : ℕ) {n : ℕ} (hn : 1 ≤ n) : Measurable (pair D h n) :=
  (W_meas D hn).mul (W_meas D (by omega))

lemma ratio_le {i : ℕ} (hi : 1 ≤ i) (h : ℕ) : D.u i / D.u (i+h) ≤ rate D h := by
  have hr := zero_lt_one.trans D.hr
  have hh : D.ρ ^ h * D.u i ≤ D.u (i+h) := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hr.le).trans
        ((le_div_iff₀ (D.hu _ (by omega : 1 ≤ i+h))).mp (D.hg (i+h) (by omega)))
  rw [rate, zpow_neg, zpow_natCast, ← one_div, div_le_div_iff₀ (D.hu (i+h) (by omega)) (by positivity),
    one_mul, mul_comm]
  exact hh

/-- The fluctuation parameter is chosen so that `N^(1-2a) = (N^ε)^8`. -/
def eps := (1-2*D.a)/8
lemma eps_pos : 0 < eps D := by unfold eps; linarith [D.ha2]

def size (N : ℕ) := (N : ℝ) ^ eps D
def gap (N : ℕ) := ⌈size D N⌉₊
def step (N : ℕ) := 2 * gap D N

def tiny (N : ℕ) := 1 / (N : ℝ)^16
def cap (N : ℕ) := (N : ℝ)^6

def cost (N : ℕ) := (2*D.L+2 : ℝ) * tiny N

def overhead (N : ℕ) := 2*cap N*N*cost D N

structure Ready (N : ℕ) : Prop where
  hN : 1 ≤ N
  hsize : 2 ≤ size D N
  hlog : Real.log (cap N) ≤ size D N
  hstep : step D N ≤ N
  hcost : 2 * overhead D N + cap N * cost D N + 4 * cap N * tiny N ≤ 1 / (N : ℝ)
  large : ∀ i ∈ shell N, 1 / D.u i ≤ tiny N
  sep : ∀ i ∈ shell N, ∀ j ∈ shell N, i + gap D N ≤ j → D.u i / D.u j ≤ tiny N

lemma step_bound {N : ℕ} (hs : 2 ≤ size D N) : (step D N : ℝ) ≤ 4 * size D N := by
  unfold step gap
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ size D N by linarith)]

private lemma overhead_bound {N : ℕ} (hn : (32 : ℝ) ≤ N) (hL : (D.L : ℝ) ≤ N) :
    2 * overhead D N + cap N * cost D N + 4 * cap N * tiny N ≤ 1 / (N : ℝ) := by
  have h1 : (1 : ℝ) ≤ N := by linarith
  have hp : (0 : ℝ) < N := by linarith
  unfold overhead cap cost tiny
  field_simp
  have h2 := pow_le_pow_right₀ h1 (show 3 ≤ 9 by decide)
  have h3 := mul_le_mul_of_nonneg_right hn (sq_nonneg (N : ℝ))
  have h4 := mul_le_mul_of_nonneg_right hL hp.le
  have h5 := pow_le_pow_right₀ h1 (show 1 ≤ 2 by decide)
  nlinarith only [h1, h2, h3, h4, h5, hL]

lemma ready_eventually : ∀ᶠ N : ℕ in atTop, Ready D N := by
  have hc := sub_pos.mpr D.hr
  have hg (n : ℕ) (hn : 1 ≤ n) : 1 + (D.ρ-1) * (n : ℝ)^(-(0 : ℝ)) ≤ D.u (n+1) / D.u n := by
    simpa using D.hg n hn
  have hlarge := gap_pow_le (le_refl 0) zero_lt_one hc D.hu hg 16
  have hsep := gap_shell_ratio (le_refl 0) zero_lt_one hc D.hu hg (eps_pos D) 16
  have ht : Tendsto (size D) atTop atTop :=
    (tendsto_rpow_atTop (eps_pos D)).comp tendsto_natCast_atTop_atTop
  have hl := ((isLittleO_log_rpow_atTop (eps_pos D)).const_mul_left (6 : ℝ)).def one_pos
  have hs := (tendsto_rpow_atTop (show 0 < 1 - eps D by unfold eps; linarith [D.ha])).eventually
    (eventually_ge_atTop 4)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop 32, eventually_ge_atTop D.L,
      ht.eventually (eventually_ge_atTop 2), tendsto_natCast_atTop_atTop.eventually hl,
      tendsto_natCast_atTop_atTop.eventually hs, hlarge, hsep]
    with N hN h32 hL hsize hlog hstep hu hsep'
  have hp : (0 : ℝ) < N := by positivity
  have hsz : 0 < size D N := by linarith
  refine ⟨hN, hsize, ?_, ?_, overhead_bound D (by exact_mod_cast h32) (by exact_mod_cast hL), ?_, ?_⟩
  · rw [cap, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < (N : ℝ) ^ eps D from hsz)] at hlog
    exact (le_abs_self _).trans hlog
  · rw [Real.rpow_sub hp, Real.rpow_one] at hstep
    exact_mod_cast (step_bound D hsize).trans ((le_div_iff₀ hsz).mp hstep)
  · intro i hi
    have hi' := (mem_Ico.mp hi).1
    exact one_div_le_one_div_of_le (by positivity) (hu.trans (gap_mono hc D.hu hg hN hi'))
  · intro i hi j hj hij
    have hj' := hN.trans (mem_Ico.mp hj).1
    rw [tiny, div_le_div_iff₀ (D.hu j hj') (by positivity), one_mul]
    apply hsep' i hi j hj
    have h1 : (i : ℝ) + gap D N ≤ j := by exact_mod_cast hij
    exact (add_le_add_right (Nat.le_ceil _) _).trans h1

end ST.Lag
