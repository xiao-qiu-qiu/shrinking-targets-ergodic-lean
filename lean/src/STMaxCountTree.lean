import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Dyadic prefix bounds with a separate normalization at the right end of every
node. Endpoints are exclusive, so `mass a A m` includes the indices below `m`.
-/

open Finset
open scoped Classical

namespace ST.MaxCount

noncomputable section

variable (a : ℝ) (A : Set ℕ) (X : ℕ → ℝ → ℝ)

def block (l r : ℕ) := (Ico l r).filter (· ∈ A)

def mass (r : ℕ) : ℝ := 1 + ∑ n ∈ block A 1 r, (n : ℝ) ^ (-a)

def discrepancy (l r : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ block A l r, (X n y - (n : ℝ) ^ (-a))

lemma block_add (f : ℕ → ℝ) {l m r : ℕ} (hl : l ≤ m) (hr : m ≤ r) :
    (∑ n ∈ block A l m, f n) + (∑ n ∈ block A m r, f n) =
      ∑ n ∈ block A l r, f n := by
  simp only [block, sum_filter]
  exact sum_Ico_consecutive _ hl hr

lemma discrepancy_add {l m r : ℕ} (hl : l ≤ m) (hr : m ≤ r) (y : ℝ) :
    discrepancy a A X l m y + discrepancy a A X m r y = discrepancy a A X l r y :=
  block_add A _ hl hr

lemma one_le_mass (r : ℕ) : 1 ≤ mass a A r := by
  unfold mass
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

lemma mass_pos (r : ℕ) : 0 < mass a A r := lt_of_lt_of_le zero_lt_one (one_le_mass a A r)

lemma mass_mono : Monotone (mass a A) := by
  intro l r hlr
  unfold mass block
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Ico_subset_Ico le_rfl hlr)) (fun _ _ _ => by positivity)) _

lemma mass_sub {l r : ℕ} (hl : 1 ≤ l) (hr : l ≤ r) :
    mass a A r - mass a A l = ∑ n ∈ block A l r, (n : ℝ) ^ (-a) := by
  unfold mass
  rw [← block_add A _ hl hr]
  abel

def node (l r : ℕ) (y : ℝ) : ℝ := discrepancy a A X l r y ^ 2 / mass a A r

def energy : ℕ → ℕ → ℝ → ℝ
  | 0, l, y => node a A X l (l + 1) y
  | k + 1, l, y => node a A X l (l + 2 ^ (k + 1)) y +
      (energy k l y + energy k (l + 2 ^ k) y)

lemma node_nonneg (l r : ℕ) (y : ℝ) : 0 ≤ node a A X l r y :=
  div_nonneg (sq_nonneg _) (mass_pos a A r).le

lemma energy_nonneg (k l : ℕ) (y : ℝ) : 0 ≤ energy a A X k l y := by
  induction k generalizing l with
  | zero => exact node_nonneg a A X l (l + 1) y
  | succ k ih =>
    rw [energy]
    exact add_nonneg (node_nonneg ..) (add_nonneg (ih _) (ih _))

private lemma abs_le_normalized (x t : ℝ) (ht : 0 < t) :
    |x| ≤ (1 + x ^ 2 / t) * Real.sqrt t := by
  have hs := Real.sqrt_pos.2 ht
  have he : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  calc
    |x| ≤ (t + x ^ 2) / Real.sqrt t := by
      rw [le_div_iff₀ hs]
      nlinarith [sq_nonneg (|x| - Real.sqrt t), sq_abs x, mul_nonneg (abs_nonneg x) hs.le]
    _ = _ := by field_simp; ring_nf; nlinarith

lemma whole_le (k l : ℕ) (y : ℝ) :
    |discrepancy a A X l (l + 2 ^ k) y| ≤
      (1 + energy a A X k l y) * Real.sqrt (mass a A (l + 2 ^ k)) := by
  refine (abs_le_normalized _ _ (mass_pos a A (l + 2 ^ k))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply add_le_add_right
  change node a A X l (l + 2 ^ k) y ≤ energy a A X k l y
  cases k with
  | zero => simp [energy]
  | succ k =>
    rw [energy]
    exact le_add_of_nonneg_right (add_nonneg (energy_nonneg ..) (energy_nonneg ..))

/-- Follow the unique path to the endpoint. At most one whole left child is
charged per level, and each of its normalizers is bounded by the prefix mass. -/
lemma prefix_le (k l m : ℕ) (hl : l ≤ m) (hr : m ≤ l + 2 ^ k) (y : ℝ) :
    |discrepancy a A X l m y| ≤
      (k + 1 + energy a A X k l y) * Real.sqrt (mass a A m) := by
  induction k generalizing l with
  | zero =>
    by_cases he : m = l
    · subst m
      have h := energy_nonneg a A X 0 l y
      simp only [discrepancy, block, Ico_self, filter_empty, sum_empty, abs_zero]
      positivity
    · have he' : m = l + 2 ^ 0 := by omega
      simpa [he'] using whole_le a A X 0 l y
  | succ k ih =>
    have hn := node_nonneg a A X l (l + 2 ^ (k + 1)) y
    have hR := energy_nonneg a A X k (l + 2 ^ k) y
    rw [energy, Nat.cast_succ]
    by_cases hm : m ≤ l + 2 ^ k
    · exact (ih l hl hm).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    · have hmid : l + 2 ^ k ≤ m := by omega
      have hright : m ≤ l + 2 ^ k + 2 ^ k := by rw [pow_succ] at hr; omega
      have hL := energy_nonneg a A X k l y
      rw [← discrepancy_add a A X (Nat.le_add_right l (2 ^ k)) hmid]
      refine (abs_add_le _ _).trans ((add_le_add
        ((whole_le a A X k l y).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mass_mono a A hmid)) (by positivity)))
        (ih _ hmid hright)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

def cost (k : ℕ) (y : ℝ) : ℝ := k + 1 + energy a A X k (2 ^ k) y

lemma cost_nonneg (k : ℕ) (y : ℝ) : 0 ≤ cost a A X k y :=
  add_nonneg (by positivity) (energy_nonneg ..)

lemma dyadic_pow (d : ℝ) (k : ℕ) :
    ((↑(2 ^ k : ℕ) : ℝ) ^ d) = ((2 : ℝ) ^ d) ^ k := by
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

def weighted (d : ℝ) (k : ℕ) (y : ℝ) : ℝ := cost a A X k y / ((2 : ℝ) ^ d) ^ k

lemma weighted_nonneg (d : ℝ) (k : ℕ) (y : ℝ) : 0 ≤ weighted a A X d k y :=
  div_nonneg (cost_nonneg ..) (by positivity)

/-- Keep `M` fixed throughout the induction. A shell contributes only when
its left endpoint is at most `M`, even if the last shell is incomplete. -/
lemma shells_le {d : ℝ} (hd : 0 < d) (y : ℝ) (M k m : ℕ)
    (hm : 1 ≤ m) (hM : m ≤ M + 1) (hk : m ≤ 2 ^ k) :
    |discrepancy a A X 1 m y| ≤
      (∑ j ∈ range k, weighted a A X d j y) * (M : ℝ) ^ d * Real.sqrt (mass a A m) := by
  induction k generalizing m with
  | zero =>
    have : m = 1 := by omega
    simp [this, discrepancy, block]
  | succ k ih =>
    rw [sum_range_succ, add_mul, add_mul]
    have hw := weighted_nonneg a A X d k y
    by_cases h : m ≤ 2 ^ k
    · exact (ih m hm hM h).trans (le_add_of_nonneg_right (by positivity))
    have hmid : 2 ^ k ≤ m := by omega
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [← discrepancy_add a A X hpow hmid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ih _ hpow (hmid.trans hM) le_rfl).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mass_mono a A hmid))
        (mul_nonneg (sum_nonneg fun j _ => weighted_nonneg ..) (by positivity))
    · have hr : m ≤ 2 ^ k + 2 ^ k := by rw [pow_succ] at hk; omega
      refine (prefix_le a A X k (2 ^ k) m hmid hr y).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hbase : (↑(2 ^ k : ℕ) : ℝ) ≤ M := by exact_mod_cast (show 2 ^ k ≤ M by omega)
      have hd' := Real.rpow_le_rpow (by positivity) hbase hd.le
      rw [dyadic_pow] at hd'
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hd' hw)
      unfold weighted
      rw [div_mul_cancel₀ _ (by positivity)]
      exact le_rfl

end

end ST.MaxCount
