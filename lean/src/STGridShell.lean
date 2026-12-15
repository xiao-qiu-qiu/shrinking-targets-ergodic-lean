import STGridWeight

/-! Interpolation from the four signed grid estimates to every real phase on a shell. -/

noncomputable section
open Finset

namespace ST.Grid

def term (u : ℕ → ℝ) (M : ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  if n ≤ M then (u n : ℂ) * e ((n : ℝ) * θ) else 0

private lemma coord_sum (k : ℕ) (S : Finset ℕ) (f : ℕ → ℂ) :
    coord k (∑ n ∈ S, f n) = ∑ n ∈ S, coord k (f n) := by
  unfold coord
  split <;> simp [Complex.re_sum, Complex.im_sum]

private lemma signed_sum (u : ℕ → ℝ) (N M j k : ℕ) :
    ∑ n ∈ Ico N (2*N), gridWeight N M j k n * u n =
      ∑ n ∈ Ico N (2*N), u n +
        coord k (∑ n ∈ Ico N (2*N), term u M ((j : ℝ) / (N : ℝ)^3) n) := by
  rw [coord_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  unfold gridWeight term coord
  split <;> split <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma at_grid (u : ℕ → ℝ) {N M j : ℕ} {H : ℝ}
    (hw : ∀ k ∈ range 4, ∑ n ∈ Ico N (2*N), gridWeight N M j k n * u n ≤ H)
    (hz : |∑ n ∈ Ico N (2*N), u n| ≤ H) :
    ‖∑ n ∈ Ico N (2*N), term u M ((j : ℝ) / (N : ℝ)^3) n‖ ≤ 4*H := by
  let z := ∑ n ∈ Ico N (2*N), term u M ((j : ℝ) / (N : ℝ)^3) n
  have hb (k : ℕ) (hk : k < 4) : coord k z ≤ 2*H := by
    have h := hw k (mem_range.mpr hk)
    rw [signed_sum] at h
    unfold z
    linarith only [h, (abs_le.mp hz).1]
  have hr : |z.re| ≤ 2*H := abs_le.mpr
    ⟨neg_le.mp (show -z.re ≤ 2*H from hb 1 (by decide)), hb 0 (by decide)⟩
  have hi : |z.im| ≤ 2*H := abs_le.mpr
    ⟨neg_le.mp (show -z.im ≤ 2*H from hb 3 (by decide)), hb 2 (by decide)⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [hr, hi])

private lemma nearby {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    ∃ j ∈ range (N^3), ∀ n ∈ Ico N (2*N),
      ‖e ((n : ℝ) * θ) - e ((n : ℝ) * ((j : ℝ) / (N : ℝ)^3))‖ ≤ 16 / (N : ℝ) := by
  let x := Int.fract θ
  let D := (N : ℝ)^3
  have hD : 0 < D := by unfold D; positivity
  let j := ⌊x * D⌋₊
  have hj : (j : ℝ) ≤ x * D := Nat.floor_le (mul_nonneg (Int.fract_nonneg θ) hD.le)
  have hj' : x * D < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx : x < 1 := Int.fract_lt_one θ
  have hjD := hj.trans_lt (mul_lt_mul_of_pos_right hx hD)
  rw [one_mul] at hjD
  refine ⟨j, mem_range.mpr ?_, ?_⟩
  · unfold D at hjD
    exact_mod_cast hjD
  intro n hn
  have hn' : (n : ℝ) ≤ 2*N := by exact_mod_cast (mem_Ico.mp hn).2.le
  have he : e ((n : ℝ) * θ) = e ((n : ℝ) * x) := by
    rw [← wave_coe, ← wave_coe, show (x : Tor) = (θ : Tor) from AddCircle.coe_fract θ]
  have herr : |x - (j : ℝ) / D| ≤ 1 / D := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hD).mpr hj)), le_div_iff₀ hD,
      sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith only [hj']
  rw [he]
  refine (e_lipschitz _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    _ ≤ 8 * (2 * (N : ℝ) * (1/D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hn' herr (abs_nonneg _) (by positivity)) (by norm_num)
    _ ≤ _ := by
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      unfold D
      field_simp
      linarith only [h1]

lemma centered_bound {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {X : ℕ → ℝ}
    (hx : ∀ n, X n = 0 ∨ X n = 1) (n : ℕ) (hn : 1 ≤ n) :
    |X n - (n : ℝ)^(-a)| ≤ 1 := by
  have h1 : (n : ℝ)^(-a) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : (1 : ℝ) ≤ n) (neg_nonpos.mpr ha.1.le)
  have h0 : 0 ≤ (n : ℝ)^(-a) := by positivity
  rcases hx n with h | h <;> rw [h, abs_le] <;> constructor <;> linarith

lemma term_bound {u : ℕ → ℝ} (M : ℕ) (θ : ℝ) (n : ℕ) (hu : |u n| ≤ 1) :
    ‖term u M θ n‖ ≤ 1 := by
  unfold term
  split
  · rwa [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · simp

private lemma interpolate {u : ℕ → ℝ} (hu : ∀ n, 1 ≤ n → |u n| ≤ 1)
    {N : ℕ} (hN : 0 < N) (M : ℕ) (θ : ℝ) {H : ℝ}
    (hgrid : ∀ j ∈ range (N^3),
      ‖∑ n ∈ Ico N (2*N), term u M ((j : ℝ) / (N : ℝ)^3) n‖ ≤ H) :
    ‖∑ n ∈ Ico N (2*N), term u M θ n‖ ≤ 16 + H := by
  obtain ⟨j, hj, hnear⟩ := nearby hN θ
  let t := (j : ℝ) / (N : ℝ)^3
  refine (norm_le_norm_sub_add _ (∑ n ∈ Ico N (2*N), term u M t n)).trans
    (add_le_add ?_ (hgrid j hj))
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Ico N (2*N), 16 / (N : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := hN.trans_le (mem_Ico.mp hn).1
      by_cases h : n ≤ M
      · simp only [term, ite_eq_left h, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hu n hn1)).trans (hnear n hn)
      · simp only [term, ite_eq_right h, sub_zero, norm_zero]
        positivity
    _ = 16 := by
      rw [sum_const, Nat.card_Ico, show 2*N-N = N by omega, nsmul_eq_mul]
      field_simp

/-- All prefix lengths are permitted. A cutoff past the shell is equivalent to
the last grid cutoff `2*N-1`. -/
lemma shell {u : ℕ → ℝ} (hu : ∀ n, 1 ≤ n → |u n| ≤ 1) {b : ℝ} (hb : 0 < b)
    {N : ℕ} (hN : 0 < N)
    (hw : ∀ M ∈ range (2*N), ∀ j ∈ range (N^3), ∀ k ∈ range 4,
      ∑ n ∈ Ico N (2*N), gridWeight N M j k n * u n ≤ 10 * (N : ℝ)^b)
    (hz : |∑ n ∈ Ico N (2*N), u n| ≤ 10 * (N : ℝ)^b) (M : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ico N (2*N), term u M θ n‖ ≤ 56 * (N : ℝ)^b := by
  let m := min M (2*N-1)
  have hm : m ∈ range (2*N) := mem_range.mpr (by unfold m; omega)
  have he : ∑ n ∈ Ico N (2*N), term u M θ n = ∑ n ∈ Ico N (2*N), term u m θ n := by
    apply sum_congr rfl
    intro n hn
    have hn' := (mem_Ico.mp hn).2
    have hiff : n ≤ M ↔ n ≤ m := by unfold m; omega
    simp only [term, hiff]
  rw [he]
  have hgrid := fun j hj => at_grid u (hw m hm j hj) hz
  exact (interpolate hu hN m θ hgrid).trans (by
    linarith only [Real.one_le_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ N) hb.le])

end ST.Grid
