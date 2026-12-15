import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! Two finite Cauchy–Schwarz estimates for powers of a symmetric kernel.
The product label remembers both halves of the walk, in order. -/

open Finset
noncomputable section
namespace ST.Walk

structure Graph where
  Label : Type
  labels : Finset Label
  left : Label → ℕ
  right : Label → ℕ
  weight : Label → ℕ → ℕ → ℝ

namespace Graph

variable (G : Graph) (B : Finset ℕ)

def kernel (i j : ℕ) : ℝ := ∑ a ∈ G.labels, G.weight a i j

def mass : ℝ := ∑ i ∈ B, ∑ j ∈ B, G.kernel i j

def square : Graph where
  Label := G.Label × G.Label
  labels := G.labels ×ˢ G.labels
  left a := G.left a.1 * G.left a.2
  right a := G.right a.1 * G.right a.2
  weight a i j := ∑ k ∈ B, G.weight a.1 i k * G.weight a.2 k j

def iter : ℕ → Graph
  | 0 => G
  | r + 1 => (iter r).square B

theorem kernel_square (i j : ℕ) :
    (G.square B).kernel i j = ∑ k ∈ B, G.kernel i k * G.kernel k j := by
  simp only [kernel, square, sum_product, sum_mul_sum]
  simp_rw [sum_comm (s := G.labels) (t := B)]

variable {G}

theorem symm_square (hs : ∀ i j, G.kernel i j = G.kernel j i) (i j : ℕ) :
    (G.square B).kernel i j = (G.square B).kernel j i := by
  rw [kernel_square, kernel_square]
  exact sum_congr rfl fun k _ => by rw [hs i k, hs k j, mul_comm]

theorem symm_iter (hs : ∀ i j, G.kernel i j = G.kernel j i) (r : ℕ) (i j : ℕ) :
    (G.iter B r).kernel i j = (G.iter B r).kernel j i := by
  induction r generalizing i j with
  | zero => exact hs i j
  | succ r ih => exact symm_square B ih i j

private theorem mass_square (hs : ∀ i j, G.kernel i j = G.kernel j i) :
    (G.square B).mass B = ∑ i ∈ B, (∑ j ∈ B, G.kernel i j) ^ 2 := by
  simp only [mass, kernel_square]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sq, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i k]

private theorem mass_sq_le (hs : ∀ i j, G.kernel i j = G.kernel j i) :
    (G.mass B) ^ 2 ≤ B.card * (G.square B).mass B := by
  rw [mass_square B hs]
  exact sq_sum_le_card_mul_sum_sq

private theorem mass_sq_le_trace (hs : ∀ i j, G.kernel i j = G.kernel j i) :
    (G.mass B) ^ 2 ≤ (B.card : ℝ) ^ 2 * ∑ i ∈ B, (G.square B).kernel i i := by
  refine (mass_sq_le B hs).trans ?_
  rw [mass_square B hs, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [kernel_square]
  have heq : (∑ j ∈ B, G.kernel i j * G.kernel j i) = ∑ j ∈ B, G.kernel i j ^ 2 :=
    sum_congr rfl fun j _ => by rw [hs j i, sq]
  rw [heq]
  exact sq_sum_le_card_mul_sum_sq

private theorem mass_pow_le (hs : ∀ i j, G.kernel i j = G.kernel j i)
    (hn : 0 ≤ G.mass B) (r : ℕ) :
    (G.mass B) ^ (2 ^ r) ≤ (B.card : ℝ) ^ (2 ^ r - 1) * (G.iter B r).mass B := by
  induction r with
  | zero => simp [iter]
  | succ r ih =>
    have hp : 0 < 2 ^ r := pow_pos (by decide : 0 < (2 : ℕ)) _
    rw [pow_succ, pow_mul, iter]
    refine (pow_le_pow_left₀ (pow_nonneg hn _) ih 2).trans ?_
    rw [mul_pow, ← pow_mul]
    refine (mul_le_mul_of_nonneg_left (mass_sq_le B (symm_iter B hs r))
      (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    rw [← mul_assoc, ← pow_succ, show (2 ^ r - 1) * 2 + 1 = 2 ^ r * 2 - 1 by omega]

/-- Square the kernel `r` times, then apply Cauchy–Schwarz to both endpoints. -/
theorem trace_bound (hs : ∀ i j, G.kernel i j = G.kernel j i)
    (hn : 0 ≤ G.mass B) (r : ℕ) :
    (G.mass B) ^ (2 ^ r * 2) ≤
      (B.card : ℝ) ^ (2 ^ r * 2) * ∑ i ∈ B, (G.iter B (r + 1)).kernel i i := by
  have hp : 0 < 2 ^ r := pow_pos (by decide : 0 < (2 : ℕ)) _
  rw [pow_mul, iter]
  refine (pow_le_pow_left₀ (pow_nonneg hn _) (mass_pow_le B hs hn r) 2).trans ?_
  rw [mul_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left (mass_sq_le_trace B (symm_iter B hs r))
    (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [← mul_assoc, ← pow_add, show (2 ^ r - 1) * 2 + 2 = 2 ^ r * 2 by omega]

end Graph
end ST.Walk
