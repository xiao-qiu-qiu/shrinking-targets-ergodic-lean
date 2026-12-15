import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Growth and separation of a positive sublacunary sequence. No condition at
index zero is used. The log increment estimate is uniform up to `2 * N`, so
it applies both to the initial segment and to any pair within the shell. -/

open Filter Finset

namespace ST

variable {u : ℕ → ℝ} {δ c : ℝ}
    (hd : 0 ≤ δ) (hd1 : δ < 1) (hc : 0 < c)
    (hu : ∀ n, 1 ≤ n → 0 < u n)
    (hg : ∀ n : ℕ, 1 ≤ n → 1 + c * (n : ℝ) ^ (-δ) ≤ u (n + 1) / u n)

include hc hu hg in
theorem gap_strictMonoOn : StrictMonoOn u (Set.Ici 1) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Ici
  intro n _ hn _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have h : 1 < u (n + 1) / u n :=
    (lt_add_of_pos_right 1 (show 0 < c * (n : ℝ) ^ (-δ) by positivity)).trans_le (hg n hn)
  exact (one_lt_div (hu n hn)).mp h

include hc hu hg in
theorem gap_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : u i ≤ u j :=
  (gap_strictMonoOn hc hu hg).monotoneOn hi (hi.trans hij) hij

private lemma gap_weight_lower (hd : 0 ≤ δ) (hd1 : δ < 1)
    {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ 2 * N) :
    (N : ℝ) ^ (-δ) / 2 ≤ (n : ℝ) ^ (-δ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ 2 * N := by exact_mod_cast hnN
  have h := Real.rpow_le_rpow_of_nonpos hp hle (neg_nonpos.mpr hd)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h
  refine le_trans ?_ h
  have htwo := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
    (neg_le_neg hd1.le)
  rw [Real.rpow_neg_one] at htwo
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right htwo (by positivity)

include hd hd1 hc hu hg

private lemma gap_log_step {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ 2 * N) :
    c / (2 * (1 + c)) * (N : ℝ) ^ (-δ) ≤ Real.log (u (n + 1)) - Real.log (u n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw := gap_weight_lower hd hd1 hn hnN
  have htop := Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr hd)
  have hx : 0 ≤ c * (n : ℝ) ^ (-δ) := by positivity
  rw [← Real.log_div (hu _ (by omega)).ne' (hu _ hn).ne']
  calc
    _ = c * ((N : ℝ) ^ (-δ) / 2) / (1 + c) := by field_simp
    _ ≤ c * (n : ℝ) ^ (-δ) / (1 + c) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hc.le) (by positivity)
    _ ≤ c * (n : ℝ) ^ (-δ) / (1 + c * (n : ℝ) ^ (-δ)) :=
      div_le_div_of_nonneg_left hx (by positivity)
        (add_le_add_right (mul_le_of_le_one_right hc.le htop) _)
    _ = 1 - (1 + c * (n : ℝ) ^ (-δ))⁻¹ := by field_simp; ring
    _ ≤ Real.log (1 + c * (n : ℝ) ^ (-δ)) := Real.one_sub_inv_le_log_of_pos (by positivity)
    _ ≤ _ := Real.log_le_log (by positivity) (hg n hn)

private lemma gap_log_diff {N i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 2 * N) :
    ((j : ℝ) - i) * (c / (2 * (1 + c)) * (N : ℝ) ^ (-δ)) ≤
      Real.log (u j) - Real.log (u i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hs := gap_log_step hd hd1 hc hu hg (hi.trans hij) (Nat.le_of_succ_le hj)
    rw [Nat.cast_succ]
    linarith [ih (Nat.le_of_succ_le hj)]

/-- The exponent here is exact. It will cancel the denominator in the Fourier
decay exponent. -/
theorem gap_log_growth :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ (1 - δ) ≤ Real.log (u N) := by
  let D := c / (2 * (1 + c))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D / 4, by positivity, ?_⟩
  have ht : Tendsto (fun N : ℕ => D / 4 * (N : ℝ) ^ (1 - δ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (sub_pos.mpr hd1)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (-Real.log (u 1)))]
    with N hN h
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have hdiff := gap_log_diff hd hd1 hc hu hg (i := 1) (j := N) (N := N)
    le_rfl (by omega) (by omega)
  have hmain : D / 2 * (N : ℝ) ^ (1 - δ) ≤ Real.log (u N) - Real.log (u 1) := by
    refine le_trans ?_ hdiff
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one, Nat.cast_one]
    change D / 2 * ((N : ℝ) * (N : ℝ) ^ (-δ)) ≤ (N - 1 : ℝ) * (D * (N : ℝ) ^ (-δ))
    linarith [mul_le_mul_of_nonneg_right (show (N : ℝ) / 2 ≤ N - 1 by linarith)
      (show 0 ≤ D * (N : ℝ) ^ (-δ) by positivity)]
  change -Real.log (u 1) ≤ D / 4 * (N : ℝ) ^ (1 - δ) at h
  linarith

omit hd hd1 hc hu hg in
private lemma eventually_log_pow_le {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, Real.log ((N : ℝ) ^ A) ≤ K * (N : ℝ) ^ r := by
  have h := ((isLittleO_log_rpow_atTop hr).const_mul_left (A : ℝ)).def hK
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  rw [Real.log_pow]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hN
  exact (le_abs_self _).trans hN

theorem gap_pow_le (A : ℕ) : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ A ≤ u N := by
  obtain ⟨K, hK, h⟩ := gap_log_growth hd hd1 hc hu hg
  filter_upwards [eventually_ge_atTop 1, h, eventually_log_pow_le hK (sub_pos.mpr hd1) A]
    with N hN hlog hpow
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  exact (Real.log_le_log_iff (by positivity) (hu N hN)).mp (hpow.trans hlog)

theorem gap_shell_ratio {b : ℝ} (hb : δ < b) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ Ico N (2 * N), ∀ j ∈ Ico N (2 * N),
      (i : ℝ) + (N : ℝ) ^ b ≤ j → u i * (N : ℝ) ^ A ≤ u j := by
  have hD : 0 < c / (2 * (1 + c)) := by positivity
  filter_upwards [eventually_ge_atTop 1, eventually_log_pow_le hD (sub_pos.mpr hb) A]
    with N hN hp
  intro i hi j hj hij
  obtain ⟨hNi, _⟩ := mem_Ico.mp hi
  obtain ⟨hNj, hjN⟩ := mem_Ico.mp hj
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hi' := hu i (hN.trans hNi)
  have hle : i ≤ j := by
    exact_mod_cast (show (i : ℝ) ≤ j from (le_add_of_nonneg_right (by positivity)).trans hij)
  have hdiff := gap_log_diff hd hd1 hc hu hg (hN.trans hNi) hle hjN.le
  rw [← Real.log_le_log_iff (by positivity) (hu j (hN.trans hNj)),
    Real.log_mul hi'.ne' (by positivity), add_comm, ← le_sub_iff_add_le]
  refine hp.trans (le_trans ?_ hdiff)
  rw [sub_eq_add_neg, Real.rpow_add hpos, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma gap_ordered_separation {N i j : ℕ} (hN : 1 ≤ N) (hlarge : (2 : ℝ) < c * N)
    (hi : i ∈ Ico N (2 * N)) (hij : i < j) :
    u N / (N : ℝ) ^ 2 < u j - u i := by
  obtain ⟨hNi, hiN⟩ := mem_Ico.mp hi
  have hi' := hN.trans hNi
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by linarith
  have hstep := (le_div_iff₀ (hu i hi')).mp (hg i hi')
  have hsmall : 1 / (N : ℝ) ^ 2 < c * (i : ℝ) ^ (-δ) := by
    have hw := gap_weight_lower hd hd1 hi' hiN.le
    have hlow := Real.rpow_le_rpow_of_exponent_le hN' (neg_le_neg hd1.le)
    rw [Real.rpow_neg_one] at hlow
    calc
      _ < c * ((N : ℝ)⁻¹ / 2) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hlow (by norm_num)).trans hw)
        hc.le
  calc
    _ = 1 / (N : ℝ) ^ 2 * u N := by ring
    _ < c * (i : ℝ) ^ (-δ) * u N := mul_lt_mul_of_pos_right hsmall (hu N hN)
    _ ≤ c * (i : ℝ) ^ (-δ) * u i :=
      mul_le_mul_of_nonneg_left (gap_mono hc hu hg hN hNi) (by positivity)
    _ ≤ u (i + 1) - u i := by linarith
    _ ≤ u j - u i := sub_le_sub_right (gap_mono hc hu hg (by omega) hij) _

theorem gap_shell_separation :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ Ico N (2 * N), ∀ j ∈ Ico N (2 * N),
      i ≠ j → u N / (N : ℝ) ^ 2 < |u i - u j| := by
  have ht : Tendsto (fun N : ℕ => c * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop 2)] with N hN h
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [abs_sub_comm]
    exact (gap_ordered_separation hd hd1 hc hu hg hN h hi hlt).trans_le (le_abs_self _)
  · exact (gap_ordered_separation hd hd1 hc hu hg hN h hj hgt).trans_le (le_abs_self _)

end ST
