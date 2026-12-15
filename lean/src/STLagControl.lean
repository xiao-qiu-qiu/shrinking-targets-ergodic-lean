import STLagTail
import STLagSquare

/-! From bounds on the exponential tests to the shell correlation estimate. -/

open Finset MeasureTheory Filter
noncomputable section
namespace ST.Lag

variable {D : Data} {N h : ℕ} {s C y : ℝ}

private lemma score_eq (D : Data) (N h : ℕ) (y : ℝ) (hs : s^2 = 1) :
    score D N h s (window N h) y =
      stake D N * (s * corr D N h y) - 2 * (stake D N)^2 * squares D N h y -
        (window N h).card * (stake D N * bias D N h) := by
  unfold score corr squares gain
  simp only [mul_pow, hs, one_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

private lemma abs_score (hd : Ready D N) (hy : y ∉ exceptional D N) (hh : h < N) :
    stake D N * |corr D N h y| ≤ 4 * (size D N)^2 +
      2 * (stake D N)^2 * squares D N h y + stake D N * (N * bias D N h) := by
  obtain ⟨h1,h2⟩ := both_scores hd hy hh
  rw [score_eq D N h y (by norm_num : (1 : ℝ)^2 = 1)] at h1
  rw [score_eq D N h y (by norm_num : (-1 : ℝ)^2 = 1)] at h2
  have hcard : ((window N h).card : ℝ) ≤ N := by exact_mod_cast window_card N h
  have h3 := mul_le_mul_of_nonneg_right hcard (mul_nonneg (stake_pos hd).le (bias_nn D hd.hN h))
  rw [← abs_of_pos (stake_pos hd), ← abs_mul, abs_of_pos (stake_pos hd)]
  exact abs_le.mpr (by constructor <;> linarith only [h1,h2,h3])

/-- Large correlations cannot be hidden in the empirical quadratic penalty:
its coefficient after rescaling is at most `1/2`. -/
private lemma absorb {x z Q A B : ℝ} (hx : 4 ≤ x) (hQ : Q ≤ z + A*x^8)
    (h : x⁻¹ * |z| ≤ 4*x^2 + 2*(x⁻¹)^2*Q + x⁻¹*B) :
    |z| ≤ (8+4*A)*x^7 + 2*B := by
  have hx0 : 0 < x := by linarith
  have h1 : |z| ≤ 4*x^3 + 2*x⁻¹*Q + B := by
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hx0)
    refine h.trans (le_of_eq ?_)
    field_simp
  have h2 := mul_le_mul_of_nonneg_left (hQ.trans (add_le_add_left (le_abs_self z) _))
    (show 0 ≤ 2*x⁻¹ by positivity)
  have h3 : 2*x⁻¹ * |z| ≤ 1/2*|z| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg z)
    rw [← div_eq_mul_inv, div_le_iff₀ hx0]
    linarith
  have h4 : 2*x⁻¹ * (A*x^8) = 2*A*x^7 := by field_simp
  have h5 := pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 3 ≤ 7 by decide)
  linarith only [h1,h2,h3,h4,h5]

def profile (D : Data) (N h : ℕ) := (N : ℝ)^(1-D.a) * rate D h + (N : ℝ)^(1-2*D.a-eps D)

def bound (D : Data) (C : ℝ) := 8 + 4*(2*C+1) + 4*D.L

lemma bound_pos (D : Data) (hc : 0 < C) : 0 < bound D C := by unfold bound; positivity

lemma profile_ge_one (D : Data) (hN : 1 ≤ N) (h : ℕ) : 1 ≤ profile D N h := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hr := rate_pos D h
  have h1 : 1 ≤ size D N := Real.one_le_rpow hn (eps_pos D).le
  rw [profile, ← size_seven D hN]
  exact (one_le_pow₀ (n := 7) h1).trans (le_add_of_nonneg_left (by positivity))

lemma late_bound (hd : Ready D N) (hs : 4 ≤ size D N) (hy : y ∉ exceptional D N)
    (hc : 0 < C) (hcount : count D N y ≤ C*(N : ℝ)^(1-D.a)) (hh : h < N) :
    |corr D N h y| ≤ bound D C * profile D N h := by
  have he := absorb hs (squares_le hd.hN hcount h) (abs_score hd hy hh)
  have hrate := rate_pos D h
  have hsz : 0 < size D N := by linarith
  have hp := p_pos D hd.hN
  refine he.trans ?_
  rw [profile, ← size_seven D hd.hN, U_eq D hd.hN, bound, bias]
  have h1 : 0 ≤ (8 + 4*(2*C+1)) * (N * p D N * rate D h) := by positivity
  have h2 : 0 ≤ 4 * D.L * (size D N)^7 := by positivity
  linarith only [h1, h2]

lemma trivial_bound (D : Data) (hN : 1 ≤ N) (h : ℕ) (y : ℝ) : |corr D N h y| ≤ N := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ window N h, (1 : ℝ) :=
      sum_le_sum fun i hi => pair_abs D h (hN.trans (mem_Ico.mp hi).1) y
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast window_card N h

/-- A single finite enlargement of the constant handles all early shells. -/
theorem ae_corr (D : Data) : ∀ᵐ y ∂P,
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, count D (2^k) y ≤ C*((2^k : ℕ) : ℝ)^(1-D.a)) →
    ∃ B : ℝ, 0 < B ∧ ∀ k h : ℕ, h < 2^k → |corr D (2^k) h y| ≤ B * profile D (2^k) h := by
  filter_upwards [ae_good D] with y hy
  rintro ⟨C,hc,hcount⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 hy
  have hb := bound_pos D hc
  refine ⟨bound D C + (2 : ℝ)^K, by positivity, ?_⟩
  intro k h hh
  have hN : 1 ≤ (2 : ℕ)^k := one_le_pow₀ (by decide)
  have hp := profile_ge_one D hN h
  rcases le_total K k with hk | hk
  · obtain ⟨hd,hs,he⟩ := hK k hk
    exact (late_bound hd hs he hc (hcount k) hh).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (zero_le_one.trans hp))
  · refine (trivial_bound D hN h y).trans ?_
    have he : ((2^k : ℕ) : ℝ) ≤ (2 : ℝ)^K := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) hk
    exact he.trans ((le_add_of_nonneg_left hb.le).trans (le_mul_of_one_le_right (by positivity) hp))

end ST.Lag
