import STWalkKernel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith

/-! Propagation of the near-resonance inequalities along labelled walks.
For fixed labels a row has mass at most the product of the edge weights.
Counting labels divides the problem into two ordinary divisor choices per step. -/

open Finset
noncomputable section
namespace ST.Walk

def cost (a b : ℕ) : ℝ := 1 / (Real.sqrt a * Real.sqrt b)

theorem cost_nonneg (a b : ℕ) : 0 ≤ cost a b := by
  unfold cost
  positivity

private theorem cost_mul (a b c d : ℕ) : cost a b * cost c d = cost (a * c) (b * d) := by
  unfold cost
  rw [Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a),
    Real.sqrt_mul (Nat.cast_nonneg b), div_mul_div_comm, one_mul]
  congr 1
  ring

namespace Graph

def dividing (G : Graph) (v : ℕ) : Finset G.Label :=
  G.labels.filter fun a => G.left a ∣ v ∧ G.right a ∣ v

structure Valid (G : Graph) (B : Finset ℕ) (u : ℕ → ℝ) (N : ℕ) (T : ℝ) (p : ℕ) : Prop where
  size : ∀ a ∈ G.labels, G.left a ∈ Icc 1 (N ^ (40 * p)) ∧
    G.right a ∈ Icc 1 (N ^ (40 * p))
  nonneg : ∀ a ∈ G.labels, ∀ i ∈ B, ∀ j ∈ B, 0 ≤ G.weight a i j
  row : ∀ a ∈ G.labels, ∀ i ∈ B, (∑ j ∈ B, G.weight a i j) ≤ cost (G.left a) (G.right a)
  near : ∀ a ∈ G.labels, ∀ i ∈ B, ∀ j ∈ B, G.weight a i j ≠ 0 →
    |(G.left a : ℝ) * u i - (G.right a : ℝ) * u j| ≤ T * (N : ℝ) ^ (41 * p)
  count : ∀ v : ℕ, 0 < v → (G.dividing v).card ≤ v.divisors.card ^ (2 * p)

variable {G : Graph} {B : Finset ℕ} {u : ℕ → ℝ} {N p : ℕ} {T : ℝ}

theorem Valid.mass_nonneg (h : G.Valid B u N T p) : 0 ≤ G.mass B := by
  exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
    sum_nonneg fun a ha => h.nonneg a ha i hi j hj

private theorem size_mul {a b : ℕ}
    (ha : a ∈ Icc 1 (N ^ (40 * p))) (hb : b ∈ Icc 1 (N ^ (40 * p))) :
    a * b ∈ Icc 1 (N ^ (40 * (p * 2))) := by
  rw [← Nat.mul_assoc, pow_mul, sq]
  exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,
    Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2⟩

private theorem join_near (hN : 2 ≤ N) (hp : 0 < p) (hT : 0 < T)
    {a b c d : ℕ} {x y z : ℝ}
    (hb : b ≤ N ^ (40 * p)) (hc : c ≤ N ^ (40 * p))
    (h₁ : |(a : ℝ) * x - (b : ℝ) * y| ≤ T * (N : ℝ) ^ (41 * p))
    (h₂ : |(c : ℝ) * y - (d : ℝ) * z| ≤ T * (N : ℝ) ^ (41 * p)) :
    |((a * c : ℕ) : ℝ) * x - ((b * d : ℕ) : ℝ) * z| ≤ T * (N : ℝ) ^ (41 * (p * 2)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum : (c : ℝ) + b ≤ (N : ℝ) ^ (41 * p) := by
    have hp' : (2 : ℝ) ≤ (N : ℝ) ^ p :=
      hN'.trans (le_self_pow₀ (by linarith) hp.ne')
    calc
      _ ≤ (N : ℝ) ^ (40 * p) + (N : ℝ) ^ (40 * p) := by exact_mod_cast Nat.add_le_add hc hb
      _ ≤ (N : ℝ) ^ p * (N : ℝ) ^ (40 * p) := by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_right hp' (by positivity)
      _ = _ := by rw [← pow_add, show p + 40 * p = 41 * p by omega]
  have hscale (k : ℕ) (e : ℝ) : |(k : ℝ) * e| = (k : ℝ) * |e| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  push_cast
  calc
    _ = |(c : ℝ) * (a * x - b * y) + (b : ℝ) * (c * y - d * z)| := by congr 1; ring
    _ ≤ |(c : ℝ) * (a * x - b * y)| + |(b : ℝ) * (c * y - d * z)| := abs_add_le _ _
    _ ≤ ((c : ℝ) + b) * (T * (N : ℝ) ^ (41 * p)) := by
      rw [hscale c, hscale b, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
    _ ≤ (N : ℝ) ^ (41 * p) * (T * (N : ℝ) ^ (41 * p)) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by rw [← Nat.mul_assoc, pow_mul]; ring

private theorem Valid.row_mul (h : G.Valid B u N T p)
    {a b : G.Label} (ha : a ∈ G.labels) (hb : b ∈ G.labels) {i : ℕ} (hi : i ∈ B) :
    (∑ j ∈ B, ∑ k ∈ B, G.weight a i k * G.weight b k j) ≤
      cost (G.left a * G.left b) (G.right a * G.right b) := by
  rw [sum_comm, ← cost_mul]
  calc
    _ ≤ ∑ k ∈ B, G.weight a i k * cost (G.left b) (G.right b) := by
      refine sum_le_sum fun k hk => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.row b hb k hk) (h.nonneg a ha i hi k hk)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h.row a ha i hi) (cost_nonneg _ _)

private theorem Valid.count_mul (h : G.Valid B u N T p) (v : ℕ) (hv : 0 < v) :
    ((G.square B).dividing v).card ≤ v.divisors.card ^ (2 * (p * 2)) := by
  have hsub : (G.square B).dividing v ⊆ G.dividing v ×ˢ G.dividing v := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hab', hl, hr⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab'
    change G.left a * G.left b ∣ v at hl
    change G.right a * G.right b ∣ v at hr
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨ha, (dvd_mul_right _ _).trans hl, (dvd_mul_right _ _).trans hr⟩,
       mem_filter.mpr ⟨hb, (dvd_mul_left _ _).trans hl, (dvd_mul_left _ _).trans hr⟩⟩
  refine (card_le_card hsub).trans ?_
  change (G.dividing v ×ˢ G.dividing v).card ≤ _
  rw [card_product, ← Nat.mul_assoc, pow_mul, sq]
  exact Nat.mul_le_mul (h.count v hv) (h.count v hv)

theorem Valid.square (h : G.Valid B u N T p) (hN : 2 ≤ N) (hp : 0 < p) (hT : 0 < T) :
    (G.square B).Valid B u N T (p * 2) where
  size := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact ⟨size_mul (h.size a ha).1 (h.size b hb).1, size_mul (h.size a ha).2 (h.size b hb).2⟩
  nonneg := by
    rintro ⟨a, b⟩ hab i hi j hj
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact sum_nonneg fun k hk =>
      mul_nonneg (h.nonneg a ha i hi k hk) (h.nonneg b hb k hk j hj)
  row := by
    rintro ⟨a, b⟩ hab i hi
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact h.row_mul ha hb hi
  near := by
    rintro ⟨a, b⟩ hab i hi j hj hw
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    change (∑ k ∈ B, G.weight a i k * G.weight b k j) ≠ 0 at hw
    obtain ⟨k, hk, hk'⟩ := exists_ne_zero_of_sum_ne_zero hw
    obtain ⟨hak, hkb⟩ := mul_ne_zero_iff.mp hk'
    exact join_near hN hp hT (mem_Icc.mp (h.size a ha).2).2 (mem_Icc.mp (h.size b hb).1).2
      (h.near a ha i hi k hk hak) (h.near b hb k hk j hj hkb)
  count := h.count_mul

theorem Valid.iter (h : G.Valid B u N T 1) (hN : 2 ≤ N) (hT : 0 < T) (r : ℕ) :
    (G.iter B r).Valid B u N T (2 ^ r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [pow_succ]
    exact ih.square hN (pow_pos (by decide) _) hT

end Graph
end ST.Walk
