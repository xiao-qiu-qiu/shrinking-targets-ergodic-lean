import STLagData

/-! Control of the observed quadratic term by the signed correlation and
the total number of hits in the shell. -/

open Finset
noncomputable section
namespace ST.Lag

variable (D : Data)

def corr (N h : ℕ) (y : ℝ) := ∑ i ∈ window N h, pair D h i y
def squares (N h : ℕ) (y : ℝ) := ∑ i ∈ window N h, (pair D h i y)^2
def count (N : ℕ) (y : ℝ) := ∑ i ∈ shell N, X D i y

lemma U_eq {N : ℕ} (hN : 1 ≤ N) : (N : ℝ)^(1-D.a) = N * p D N := by
  rw [sub_eq_add_neg, Real.rpow_add (by positivity : (0 : ℝ) < N), Real.rpow_one, p]

lemma size_eight {N : ℕ} (hN : 1 ≤ N) : (size D N)^8 = N * (p D N)^2 := by
  have hp : (0 : ℝ) < N := by positivity
  unfold size p
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le]
  norm_num only [Nat.cast_ofNat]
  rw [show eps D * 8 = 1 + -D.a*2 by unfold eps; ring,
    Real.rpow_add hp, Real.rpow_one]

lemma size_seven {N : ℕ} (hN : 1 ≤ N) : (size D N)^7 = (N : ℝ)^(1-2*D.a-eps D) := by
  unfold size
  rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ N)]
  norm_num only [Nat.cast_ofNat]
  congr 1
  unfold eps
  ring

variable {D} {N h i : ℕ} {C y : ℝ}

private lemma small_product {u v b : ℝ} (hu : |u| ≤ b) (hv : |v| ≤ 1) : (u*v)^2 ≤ b^2 := by
  have he : |u*v| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  exact (sq_le_sq.mpr (he.trans (le_abs_self _)))

private lemma pair_sq_aux (hN : 1 ≤ N) (hi : i ∈ window N h) (D : Data) (y : ℝ) :
    (pair D h i y)^2 ≤ X D i y * X D (i+h) y + (p D N)^2 := by
  obtain ⟨hi',hj'⟩ := window_mem hi
  have hiN := (mem_Ico.mp hi').1
  have hjN := (mem_Ico.mp hj').1
  have hi1 := hN.trans hiN
  have hj1 := hN.trans hjN
  have hx (m : ℕ) : X D m y = 0 ∨ X D m y = 1 := hit_cases _ _ _
  have hw (m : ℕ) (hm : N ≤ m) (he : X D m y = 0) : |W D m y| ≤ p D N := by
    rw [W, he, zero_sub, abs_neg, abs_of_pos (p_pos D (hN.trans hm))]
    exact p_mono D hN hm
  rcases hx i with h0 | h1
  · rw [h0, zero_mul, zero_add]
    exact small_product (hw i hiN h0) (W_abs D hj1 y)
  rcases hx (i+h) with h0 | h2
  · rw [h0, mul_zero, zero_add, pair, mul_comm]
    exact small_product (hw (i+h) hjN h0) (W_abs D hi1 y)
  · rw [h1, h2, one_mul]
    have hb := small_product (W_abs D hi1 y) (W_abs D hj1 y)
    unfold pair
    linarith only [hb, sq_nonneg (p D N)]

private lemma pair_sq (hN : 1 ≤ N) (hi : i ∈ window N h) (D : Data) (y : ℝ) :
    (pair D h i y)^2 ≤ pair D h i y + p D N * (X D i y + X D (i+h) y) + (p D N)^2 := by
  obtain ⟨hi',hj'⟩ := window_mem hi
  have hiN := (mem_Ico.mp hi').1
  have hjN := (mem_Ico.mp hj').1
  refine (pair_sq_aux hN hi D y).trans (add_le_add_left ?_ _)
  have h1 := mul_le_mul_of_nonneg_right (p_mono D hN hiN) (X_nn D (i+h) y)
  have h2 := mul_le_mul_of_nonneg_right (p_mono D hN hjN) (X_nn D i y)
  have h3 := mul_nonneg (p_pos D (hN.trans hiN)).le (p_pos D (hN.trans hjN)).le
  unfold pair W
  linarith only [h1, h2, h3]

private lemma two_counts (D : Data) (N h : ℕ) (y : ℝ) :
    (∑ i ∈ window N h, (X D i y + X D (i+h) y)) ≤ count D N y + count D N y := by
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (fun i hi => (window_mem hi).1) (fun _ _ _ => X_nn _ _ _)
  · let f (i : ℕ) := i+h
    have hi : Set.InjOn f (window N h) := fun _ _ _ _ he => Nat.add_right_cancel he
    have hs : (window N h).image f ⊆ shell N := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (window_mem hi).2
    exact sum_le_sum_of_injOn f hi hs (fun _ _ => le_rfl) (fun _ _ _ => X_nn _ _ _)

/-- The estimate is uniform even when the raw correlation itself is large. -/
lemma squares_le (hN : 1 ≤ N) (hc : count D N y ≤ C * (N : ℝ)^(1-D.a)) (h : ℕ) :
    squares D N h y ≤ corr D N h y + (2*C+1) * (size D N)^8 := by
  have hp := p_pos D hN
  have hcard : ((window N h).card : ℝ) ≤ N := by exact_mod_cast window_card N h
  refine (sum_le_sum (s := window N h) (fun i hi => pair_sq hN hi D y)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [U_eq D hN] at hc
  rw [size_eight D hN]
  have h1 := mul_le_mul_of_nonneg_left ((two_counts D N h y).trans (add_le_add hc hc)) hp.le
  have h2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg (p D N))
  unfold corr
  linarith only [h1, h2]

end ST.Lag
