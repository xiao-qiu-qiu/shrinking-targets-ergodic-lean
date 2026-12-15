import STMaxCountTree
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Integrated dyadic energy. At each level the log increments telescope, including
for sparse sets `A` and for blocks containing no element of `A`.
-/

open Filter Finset MeasureTheory
open scoped Classical

namespace ST.MaxCount

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℝ} (A : Set ℕ) {X : ℕ → ℝ → ℝ}

lemma integrable_node (a : ℝ) (hm : ∀ n, Measurable (X n)) (hb : ∀ n y, |X n y| ≤ 1)
    (l r : ℕ) : Integrable (node a A X l r) ν := by
  have hmeas : Measurable (discrepancy a A X l r) :=
    (block A l r).measurable_fun_sum fun n _ => (hm n).sub measurable_const
  have hi : Integrable (fun y => discrepancy a A X l r y ^ 2) ν := by
    refine (integrable_const ((∑ n ∈ block A l r, (1 + |(n : ℝ) ^ (-a)|)) ^ 2)).mono'
      (hmeas.pow_const _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ =>
      (abs_sub _ _).trans (add_le_add_left (hb n y) _))
  exact hi.div_const _

lemma integrable_energy (a : ℝ) (hm : ∀ n, Measurable (X n)) (hb : ∀ n y, |X n y| ≤ 1)
    (k l : ℕ) : Integrable (energy a A X k l) ν := by
  induction k generalizing l with
  | zero => exact integrable_node A a hm hb _ _
  | succ k ih =>
    exact (integrable_node A a hm hb l (l + 2 ^ (k + 1))).add
      ((ih l).add (ih (l + 2 ^ k)))

lemma integrable_cost (a : ℝ) (hm : ∀ n, Measurable (X n)) (hb : ∀ n y, |X n y| ≤ 1)
    (k : ℕ) : Integrable (cost a A X k) ν :=
  (integrable_const ((k : ℝ) + 1)).add (integrable_energy A a hm hb _ _)

def variance (ν : Measure ℝ) (a : ℝ) (X : ℕ → ℝ → ℝ) (d : ℝ) (N : ℕ) : Prop :=
  ∀ B : Finset ℕ, B ⊆ Ico N (2 * N) →
    (∫ y, (∑ n ∈ B, (X n y - (n : ℝ) ^ (-a))) ^ 2 ∂ν) ≤
      B.card * (N : ℝ) ^ (-a + d)

private lemma relative_increment_le_log {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (t - s) / t ≤ Real.log t - Real.log s := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs ht)
  rw [Real.log_div hs.ne' ht.ne'] at h
  rw [sub_div, div_self ht.ne']
  linarith

private lemma shell_weight_le (ha : 0 < a) (ha1 : a < 1) {N n : ℕ} (hN : 1 ≤ N)
    (hn : n ∈ Ico N (2 * N)) :
    (N : ℝ) ^ (-a) ≤ 2 * (n : ℝ) ^ (-a) := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hle : (n : ℝ) ≤ 2 * N := by exact_mod_cast hhi.le
  have hpow := Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr ha.le)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
  calc
    (N : ℝ) ^ (-a) = 2 * ((2 : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-a)) := by
      rw [Real.rpow_neg_one]
      ring
    _ ≤ 2 * (n : ℝ) ^ (-a) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ha1.le))
        (by positivity)).trans hpow

omit [IsProbabilityMeasure ν] in
lemma integral_node_le (ha : 0 < a) (ha1 : a < 1) {d : ℝ} {N l r : ℕ} (hN : 1 ≤ N)
    (hv : variance ν a X d N) (hl : N ≤ l) (hlr : l ≤ r) (hr : r ≤ 2 * N) :
    (∫ y, node a A X l r y ∂ν) ≤
      2 * (N : ℝ) ^ d * (Real.log (mass a A r) - Real.log (mass a A l)) := by
  have hsub : block A l r ⊆ Ico N (2 * N) :=
    (filter_subset _ _).trans (Ico_subset_Ico hl hr)
  have hsum : ((block A l r).card : ℝ) * (N : ℝ) ^ (-a) ≤
      2 * (mass a A r - mass a A l) := by
    rw [mass_sub a A (hN.trans hl) hlr, mul_sum, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun n hn => shell_weight_le ha ha1 hN (hsub hn)
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold node
  rw [integral_div]
  calc
    _ ≤ ((block A l r).card * (N : ℝ) ^ (-a + d)) / mass a A r :=
      div_le_div_of_nonneg_right (hv _ hsub) (mass_pos a A r).le
    _ ≤ (2 * (mass a A r - mass a A l) * (N : ℝ) ^ d) / mass a A r := by
      rw [Real.rpow_add hp, ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by positivity))
        (mass_pos a A r).le
    _ = 2 * (N : ℝ) ^ d * ((mass a A r - mass a A l) / mass a A r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (relative_increment_le_log (mass_pos a A l) (mass_pos a A r)) (by positivity)

lemma integral_energy_le (ha : 0 < a) (ha1 : a < 1)
    (hm : ∀ n, Measurable (X n)) (hb : ∀ n y, |X n y| ≤ 1)
    {d : ℝ} {N : ℕ} (hN : 1 ≤ N) (hv : variance ν a X d N)
    (k l : ℕ) (hl : N ≤ l) (hr : l + 2 ^ k ≤ 2 * N) :
    (∫ y, energy a A X k l y ∂ν) ≤ (k + 1) * (2 * (N : ℝ) ^ d) *
      (Real.log (mass a A (l + 2 ^ k)) - Real.log (mass a A l)) := by
  induction k generalizing l with
  | zero =>
    simpa [energy] using integral_node_le A ha ha1 hN hv hl (Nat.le_add_right _ _) hr
  | succ k ih =>
    have he : l + 2 ^ k + 2 ^ k = l + 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hsub := he.trans_le hr
    have hL := ih l hl ((Nat.le_add_right _ _).trans hsub)
    have hR := ih (l + 2 ^ k) (hl.trans (Nat.le_add_right _ _)) hsub
    rw [he] at hR
    have h0 := integral_node_le A ha ha1 hN hv hl (Nat.le_add_right _ _) hr
    have hi := integrable_energy (ν := ν) A a hm hb k
    simp only [energy, Nat.cast_succ]
    have hLR : Integrable (fun y => energy a A X k l y + energy a A X k (l + 2 ^ k) y) ν :=
      (hi l).add (hi (l + 2 ^ k))
    rw [integral_add (integrable_node A a hm hb _ _) hLR,
      integral_add (hi l) (hi (l + 2 ^ k))]
    exact (add_le_add h0 (add_le_add hL hR)).trans (le_of_eq (by ring))

lemma mass_le (ha : 0 < a) {r : ℕ} (hr : 1 ≤ r) : mass a A r ≤ r := by
  have h : (∑ n ∈ block A 1 r, (n : ℝ) ^ (-a)) ≤ (block A 1 r).card • (1 : ℝ) := by
    apply sum_le_card_nsmul
    intro n hn
    have hn1 := (mem_Ico.mp (mem_filter.mp hn).1).1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (neg_nonpos.mpr ha.le)
  rw [nsmul_eq_mul, mul_one] at h
  have hc : (block A 1 r).card ≤ r - 1 := by
    simpa [block, Nat.card_Ico] using card_filter_le (Ico 1 r) (· ∈ A)
  refine (add_le_add_right h 1).trans ?_
  exact_mod_cast (show 1 + (block A 1 r).card ≤ r by omega)

lemma integral_cost_le (ha : 0 < a) (ha1 : a < 1)
    (hm : ∀ n, Measurable (X n)) (hb : ∀ n y, |X n y| ≤ 1)
    {d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) (hv : variance ν a X d (2 ^ k)) :
    (∫ y, cost a A X k y ∂ν) ≤ 10 * ((k : ℝ) ^ 2 * ((2 : ℝ) ^ d) ^ k) := by
  have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have he : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hlog : Real.log (mass a A (2 ^ k + 2 ^ k)) - Real.log (mass a A (2 ^ k)) ≤
      (k : ℝ) + 1 := by
    refine (sub_le_self _ (Real.log_nonneg (one_le_mass a A _))).trans ?_
    rw [he]
    refine (Real.log_le_log (mass_pos a A _) (mass_le A ha Nat.one_le_two_pow)).trans ?_
    push_cast
    rw [Real.log_pow, Nat.cast_succ]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
  have hE := integral_energy_le A ha ha1 hm hb hN hv k _ le_rfl (by omega)
  rw [dyadic_pow] at hE
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : 1 ≤ ((2 : ℝ) ^ d) ^ k :=
    one_le_pow₀ (Real.one_le_rpow (by norm_num) hd.le)
  unfold cost
  rw [integral_add (integrable_const _) (integrable_energy A a hm hb _ _),
    integral_const, probReal_univ, one_smul]
  have hq : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have hlin : (k : ℝ) + 1 ≤ 2 * k ^ 2 * ((2 : ℝ) ^ d) ^ k :=
    (show (k : ℝ) + 1 ≤ 2 * k ^ 2 by nlinarith).trans (le_mul_of_one_le_right (by positivity) hp)
  refine (add_le_add hlin (hE.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))).trans ?_
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2)
    (show 0 ≤ ((2 : ℝ) ^ d) ^ k by positivity)
  linarith

end ST.MaxCount
