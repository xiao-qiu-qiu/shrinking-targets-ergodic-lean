import STBlocks
import STTargetVariance

/-! Block square costs and the three moment bounds needed on a shell. -/

open Filter Finset MeasureTheory
noncomputable section

namespace ST

def blockCost (N m : ℕ) (u : ℕ → ℝ) (S : ℕ → Set Tor) (y : ℝ) : ℝ :=
  ∑ j ∈ range (2 * N), (∑ n ∈ block N m j, sm N u S n y) ^ 2

namespace BlockCost

def centered (a : ℝ) (N m : ℕ) (u : ℕ → ℝ) (S : ℕ → Set Tor) (y : ℝ) : ℝ :=
  ∑ j ∈ range (2 * N), (∑ n ∈ block N m j, (sm N u S n y - (n : ℝ) ^ (-a))) ^ 2

variable {a δ c b γ : ℝ} {u : ℕ → ℝ} {L : ℕ} {S : ℕ → Set Tor}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Each block contributes its centered square and the square of its expected
mass. In the latter, keep one cardinality to sum over the disjoint blocks. -/
lemma uncenter {N m : ℕ} (ha : 0 < a) (hN : 1 ≤ N) (hm : 0 < m) (y : ℝ) :
    blockCost N m u S y ≤ 2 * (centered a N m u S y +
      (N : ℝ) * (m * ((N : ℝ) ^ (-a)) ^ 2)) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hblock (j : ℕ) : (∑ n ∈ block N m j, sm N u S n y) ^ 2 ≤
      2 * ((∑ n ∈ block N m j, (sm N u S n y - (n : ℝ) ^ (-a))) ^ 2 +
        (block N m j).card * (m * ((N : ℝ) ^ (-a)) ^ 2)) := by
    let B := block N m j
    have hsum : (∑ n ∈ B, (n : ℝ) ^ (-a)) ≤ B.card * (N : ℝ) ^ (-a) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun n hn => Real.rpow_le_rpow_of_nonpos hp
        (Nat.cast_le.mpr (mem_Ico.mp (block_sub N m j hn)).1) (neg_nonpos.mpr ha.le)
    have hmass : (∑ n ∈ B, (n : ℝ) ^ (-a)) ^ 2 ≤ B.card * (m * ((N : ℝ) ^ (-a)) ^ 2) := by
      refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsum 2).trans ?_
      rw [mul_pow, sq (B.card : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (block_size N m j hm)) (sq_nonneg _))
        (by positivity)
    rw [sum_sub_distrib]
    unfold B at hmass
    linarith only [hmass, sq_nonneg ((∑ n ∈ block N m j, sm N u S n y) -
      2 * ∑ n ∈ block N m j, (n : ℝ) ^ (-a))]
  unfold blockCost centered
  refine (sum_le_sum fun j _ => hblock j).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, block_card_sum]

lemma raw_le {N : ℕ} (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ)
    (hγa : 16 * γ ≤ 1 - a) (hγb : 16 * γ ≤ 1 - b)
    (hN : 1 ≤ N) (h6 : 6 ≤ (N : ℝ) ^ γ) (y : ℝ)
    (hy : centered a N ⌈(N : ℝ) ^ b⌉₊ u S y ≤ (N : ℝ) ^ (1 - a + 2 * γ)) :
    blockCost N ⌈(N : ℝ) ^ b⌉₊ u S y ≤ (N : ℝ) ^ (2 * (1 - a) - 8 * γ) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let m := ⌈(N : ℝ) ^ b⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : (m : ℝ) ≤ 2 * (N : ℝ) ^ b := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) ^ b)).le.trans ?_
    linarith [Real.one_le_rpow h1 hb.le]
  let p := 2 * (1 - a) - 9 * γ
  have hcen : centered a N m u S y ≤ (N : ℝ) ^ p :=
    hy.trans (Real.rpow_le_rpow_of_exponent_le h1 (by unfold p; linarith))
  have hmass : (N : ℝ) * (m * ((N : ℝ) ^ (-a)) ^ 2) ≤ 2 * (N : ℝ) ^ p := by
    calc
      _ ≤ (N : ℝ) * (2 * (N : ℝ) ^ b * ((N : ℝ) ^ (-a)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' (sq_nonneg _)) hp.le
      _ = 2 * (N : ℝ) ^ (1 + (b + (-a + -a))) := by
        rw [Real.rpow_add hp 1, Real.rpow_one, Real.rpow_add hp b, Real.rpow_add hp (-a)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (by unfold p; linarith)) (by norm_num)
  refine (uncenter ha hN hm y).trans ?_
  rw [show 2 * (1 - a) - 8 * γ = γ + p by unfold p; ring, Real.rpow_add hp γ]
  linarith only [hcen, hmass, mul_le_mul_of_nonneg_right h6 (show 0 ≤ (N : ℝ) ^ p by positivity)]

variable (ha : 0 < a) (ha1 : a < 1) (hg : Gaps δ c u) (hs : Targets a L S)
    (hd : Decay a δ ν) (hγ : 0 < γ)

include ha ha1 hg hs hd hγ

lemma centered_moment :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, Integrable (centered a N m u S) ν ∧
      (∫ y, centered a N m u S y ∂ν) ≤ (N : ℝ) ^ (1 - a + γ) := by
  filter_upwards [smooth_variance ha ha1 hg hs hd γ hγ, eventually_ge_atTop 1] with N hv hN
  intro m
  have hi (j : ℕ) (_ : j ∈ range (2 * N)) :
      Integrable (fun y => (∑ n ∈ block N m j, (sm N u S n y - (n : ℝ) ^ (-a))) ^ 2) ν :=
    int_sm_centered_sq hs hN (block_sub N m j)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold centered
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum fun j _ => hv _ (block_sub N m j)).trans_eq ?_
  rw [← sum_mul, block_card_sum, show 1 - a + γ = 1 + (-a + γ) by ring,
    Real.rpow_add (by positivity) 1, Real.rpow_one]

lemma error_moment :
    ∀ᶠ N : ℕ in atTop,
      Integrable (fun y => ∑ n ∈ Ico N (2 * N), |hit u S n y - sm N u S n y|) ν ∧
      (∫ y, ∑ n ∈ Ico N (2 * N), |hit u S n y - sm N u S n y| ∂ν) ≤
        (N : ℝ) ^ (-a + γ) := by
  filter_upwards [smoothing_L1 ha ha1 hg hs hd hγ, eventually_ge_atTop 1] with N he hN
  have hi (i : ℕ) (hi : i ∈ Ico N (2 * N)) :
      Integrable (fun y => |hit u S i y - sm N u S i y|) ν :=
    ((int_bit (u i) (hs.measurable (hN.trans (mem_Ico.mp hi).1))).sub
      (int_smooth (u i) (show 0 < N ^ 40 by positivity) (S i))).abs
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * N - N = N by omega,
    show -a + γ = 1 + (-1 - a + γ) by ring, Real.rpow_add (by positivity) 1, Real.rpow_one]

lemma hit_moment :
    ∀ᶠ N : ℕ in atTop,
      Integrable (fun y => (∑ n ∈ Ico N (2 * N), (hit u S n y - (n : ℝ) ^ (-a))) ^ 2) ν ∧
      (∫ y, (∑ n ∈ Ico N (2 * N), (hit u S n y - (n : ℝ) ^ (-a))) ^ 2 ∂ν) ≤
        (N : ℝ) ^ (1 - a + γ) := by
  filter_upwards [hit_variance ha ha1 hg hs hd γ hγ, eventually_ge_atTop 1] with N hv hN
  constructor
  · refine int_sum_square (f := fun n y => hit u S n y - (n : ℝ) ^ (-a))
      (R := fun n => 1 + |(n : ℝ) ^ (-a)|) ?_ ?_
    · intro i hi
      have hm := hs.measurable (hN.trans (mem_Ico.mp hi).1)
      exact ((measurable_bit hm).comp (cont_point _).measurable).sub measurable_const
    · intro i _ y
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      unfold hit
      rcases bit_cases (S i) (point (u i) y) with h | h <;> simp [h]
  · refine (hv _ (Finset.Subset.refl _)).trans_eq ?_
    rw [Nat.card_Ico, show 2 * N - N = N by omega,
      show 1 - a + γ = 1 + (-a + γ) by ring, Real.rpow_add (by positivity) 1, Real.rpow_one]

end BlockCost
end ST
