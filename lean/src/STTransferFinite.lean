import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite multiplier bounds on a segment of a forward orbit. -/

open Finset ZMod
open scoped ComplexConjugate

noncomputable section
namespace ST.Transfer

variable {N : ℕ} [NeZero N]

/-- Parseval with the unnormalized discrete transform. -/
private lemma parseval (v : ZMod N → ℂ) :
    ∑ k, ‖dft v k‖ ^ 2 = (N : ℝ) * ∑ j, ‖v j‖ ^ 2 := by
  have inv (j : ZMod N) : ∑ k, dft v k * stdAddChar (j * k) = (N : ℂ) * v j := by
    have h := congrFun (dft_dft v) (-j)
    rw [dft_apply] at h
    simpa only [mul_neg, neg_neg, smul_eq_mul, mul_comm _ j,
      mul_comm (stdAddChar _)] using h
  have hc (k : ZMod N) : conj (dft v k) = ∑ j, stdAddChar (j * k) * conj (v j) := by
    simp only [dft_apply, smul_eq_mul, map_sum, map_mul, ← AddChar.map_neg_eq_conj, neg_neg]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj]
  calc
    _ = ∑ k, ∑ j, dft v k * stdAddChar (j * k) * conj (v j) := by
      simp only [hc, mul_sum, mul_assoc]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, inv]
      simp only [mul_sum, mul_assoc]

private def cyclic (M : ℕ) (w : ℕ → ℝ) (v : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  ∑ n ∈ Icc 1 M, (w n : ℂ) * v (j + n)

private lemma dft_cyclic (M : ℕ) (w : ℕ → ℝ) (v : ZMod N → ℂ) (k : ZMod N) :
    dft (cyclic M w v) k =
      (∑ n ∈ Icc 1 M, (w n : ℂ) * stdAddChar ((n : ZMod N) * k)) * dft v k := by
  rw [dft_apply, dft_apply, sum_mul]
  simp only [cyclic, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (n : ZMod N)) _ _ fun j => ?_
  rw [show (Equiv.addRight (n : ZMod N)) j = j + n from rfl,
    show -(j * k) = n * k + -((j + n) * k) by ring,
    AddChar.map_add_eq_mul]
  ring

private lemma char_eq (k : ZMod N) (n : ℕ) :
    stdAddChar ((n : ZMod N) * k) =
      (Real.fourierChar ((n : ℝ) * (k.val / (N : ℝ))) : ℂ) := by
  rw [show (n : ZMod N) * k = ((n * k.val : ℕ) : ZMod N) by
    rw [Nat.cast_mul, natCast_zmod_val], stdAddChar_apply, toCircle_natCast,
    Real.fourierChar_apply]
  push_cast
  congr 1
  ring

/-- A uniform multiplier estimate passes to every finite cyclic group. -/
theorem cyclic_bound {M : ℕ} {w : ℕ → ℝ} {A : ℝ}
    (hm : ∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, (w n : ℂ) *
      (Real.fourierChar ((n : ℝ) * θ) : ℂ)‖ ≤ A) (v : ZMod N → ℂ) :
    ∑ j, ‖∑ n ∈ Icc 1 M, (w n : ℂ) * v (j + n)‖ ^ 2 ≤ A ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  change ∑ j, ‖cyclic M w v j‖ ^ 2 ≤ A ^ 2 * ∑ j, ‖v j‖ ^ 2
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  apply le_of_mul_le_mul_left _ hN
  rw [mul_left_comm (N : ℝ) (A ^ 2), ← parseval, ← parseval, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [dft_cyclic, norm_mul, mul_pow]
  simp_rw [char_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm _) 2)
    (sq_nonneg _)

/-- Length `2*M` contains all the translated segments of length `M`, with no wraparound. -/
theorem segment_bound {M : ℕ} (hM : 0 < M) {w : ℕ → ℝ} {A : ℝ}
    (hm : ∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, (w n : ℂ) *
      (Real.fourierChar ((n : ℝ) * θ) : ℂ)‖ ≤ A) (v : ℕ → ℝ) {B : ℝ}
    (hb : ∀ j, |v j| ≤ B) :
    ∑ j ∈ range M, |∑ n ∈ Icc 1 M, w n * v (n + j)| ≤ M * (2 * A * B) := by
  let : NeZero (2 * M) := ⟨by omega⟩
  let V : ZMod (2 * M) → ℂ := fun j => (v j.val : ℂ)
  let i : ℕ → ZMod (2 * M) := Nat.cast
  have hi : Set.InjOn i (↑(range M) : Set ℕ) := by
    intro j hj k hk h
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    have e := congrArg ZMod.val h
    simpa only [i, val_natCast_of_lt (show j < 2 * M by omega),
      val_natCast_of_lt (show k < 2 * M by omega)] using e
  have hs : ∑ j ∈ range M, |∑ n ∈ Icc 1 M, w n * v (n + j)| ^ 2 ≤
      A ^ 2 * ((2 * M : ℝ) * B ^ 2) := by
    calc
      _ = ∑ j ∈ (range M).image i, ‖cyclic M w V j‖ ^ 2 := by
        rw [sum_image hi]
        refine sum_congr rfl fun j hj => ?_
        have e : cyclic M w V (i j) = ((∑ n ∈ Icc 1 M, w n * v (n + j) : ℝ) : ℂ) := by
          rw [cyclic, Complex.ofReal_sum]
          refine sum_congr rfl fun n hn => ?_
          have hj' := mem_range.mp hj
          have hn' := (mem_Icc.mp hn).2
          simp only [i, V, ← Nat.cast_add, val_natCast_of_lt (show n + j < 2 * M by omega),
            Nat.add_comm j n, Complex.ofReal_mul]
        rw [e, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j, ‖cyclic M w V j‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ A ^ 2 * ∑ j, ‖V j‖ ^ 2 := cyclic_bound hm V
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc
          _ ≤ ∑ _ : ZMod (2 * M), B ^ 2 := by
            refine sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            simpa only [V, Complex.norm_real, Real.norm_eq_abs] using hb j.val
          _ = _ := by simp [nsmul_eq_mul, ZMod.card]
  have hA := (norm_nonneg _).trans (hm 0)
  have hB := (abs_nonneg _).trans (hb 0)
  apply le_of_sq_le_sq _ (by positivity)
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [card_range]
  calc
    _ ≤ (M : ℝ) * (A ^ 2 * ((2 * M : ℝ) * B ^ 2)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2 * ((M : ℝ) * A * B) ^ 2 := by ring
    _ ≤ 4 * ((M : ℝ) * A * B) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = _ := by ring

end ST.Transfer
