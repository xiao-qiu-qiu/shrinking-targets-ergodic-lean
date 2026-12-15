import STDimSummable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Mass dimension of a set satisfying the shrinking-target count estimate. -/

open Filter Finset Topology
open scoped Classical

noncomputable section
namespace ST

private abbrev prefixSize (A : Set ℕ) (M : ℕ) : ℝ :=
  1 + (((Icc 1 M).filter (· ∈ A)).card : ℝ)

private abbrev prefixMass (A : Set ℕ) (a : ℝ) (M : ℕ) : ℝ :=
  1 + ∑ n ∈ Icc 1 M with n ∈ A, (n : ℝ) ^ (-a)

private theorem eventually_le_nat_rpow {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, C ≤ (M : ℝ) ^ ε :=
  ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

variable {A H : Set ℕ} {a : ℝ}

/-- Majorize each term by `M ^ c * n ^ (-(a + c))` and absorb the constant
from the convergent series into the remaining power of `M`. -/
private theorem prefixMass_upper {b : ℝ}
    (hb : max (limsup (logCount A) atTop - a) 0 < b) :
    ∀ᶠ M : ℕ in atTop, prefixMass A a M ≤ (M : ℝ) ^ b := by
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  obtain ⟨hd, hc0⟩ := max_lt_iff.mp hc
  let f (n : ℕ) := if n ∈ A then (n : ℝ) ^ (-(a + c)) else 0
  have hs : Summable f :=
    summable_of_limsup_logCount_lt (A := A) (a := a + c) (by linarith)
  have hf (n : ℕ) : 0 ≤ f n := by unfold f; split <;> positivity
  filter_upwards [eventually_ge_atTop 1,
    eventually_le_nat_rpow (sub_pos.mpr hcb) (1 + ∑' n, f n)] with M hM hC
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow := Real.one_le_rpow hM' hc0.le
  let B := (Icc 1 M).filter (· ∈ A)
  have hsum : ∑ n ∈ B, (n : ℝ) ^ (-a) ≤ (M : ℝ) ^ c * ∑' n, f n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum B (fun n _ => hf n))
      (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hint, hnA⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnM⟩ := mem_Icc.mp hint
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn1)
    calc
      (n : ℝ) ^ (-a) = (n : ℝ) ^ c * f n := by
        rw [show f n = (n : ℝ) ^ (-(a + c)) from ite_eq_left hnA, ← Real.rpow_add hn']
        congr 1
        ring
      _ ≤ (M : ℝ) ^ c * f n := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hn'.le (by exact_mod_cast hnM) hc0.le) (hf n)
  calc
    prefixMass A a M ≤ (M : ℝ) ^ c * (1 + ∑' n, f n) := by
      rw [mul_add, mul_one]
      exact add_le_add hpow hsum
    _ ≤ (M : ℝ) ^ c * (M : ℝ) ^ (b - c) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = (M : ℝ) ^ b := by rw [← Real.rpow_add (by positivity), add_comm c, sub_add_cancel]

private theorem prefixSize_le_mass (A : Set ℕ) (ha : 0 < a) {M : ℕ} (hM : 1 ≤ M) :
    prefixSize A M ≤ (M : ℝ) ^ a * prefixMass A a M := by
  unfold prefixSize prefixMass
  rw [mul_add, mul_one, mul_sum]
  refine add_le_add (Real.one_le_rpow (by exact_mod_cast hM) ha.le) ?_
  let B := (Icc 1 M).filter (· ∈ A)
  calc
    (B.card : ℝ) = ∑ _n ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ B, (M : ℝ) ^ a * (n : ℝ) ^ (-a) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn1)
      calc
        1 = (n : ℝ) ^ a * (n : ℝ) ^ (-a) := by
          rw [← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero]
        _ ≤ (M : ℝ) ^ a * (n : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hn'.le (by exact_mod_cast hnM) ha.le) (by positivity)

/-- The square-root error can be absorbed in either direction, including
when the mass stays bounded. -/
private theorem sqrt_error_comparison {X S t : ℝ} (hX : 1 ≤ X) (hS : 1 ≤ S)
    (ht : 1 ≤ t) (h : |X - S| ≤ t * Real.sqrt S) :
    X ≤ 3 * t ^ 2 * S ∧ S ≤ 3 * t ^ 2 * X := by
  have hsq : 2 * (t * Real.sqrt S) ≤ t ^ 2 + S := by
    nlinarith only [sq_nonneg (t - Real.sqrt S), Real.sq_sqrt (show 0 ≤ S by linarith)]
  have aux (y : ℝ) (hy : 1 ≤ y) : 2 * y + t ^ 2 ≤ 3 * t ^ 2 * y := by
    linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n := 2)) (show 0 ≤ y by linarith),
      mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact ⟨le_trans (by linarith) (aux S hS), le_trans (by linarith) (aux X hX)⟩

variable (ha : 0 < a)
  (hcount : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
    |(((Icc 1 M).filter (· ∈ H)).card : ℝ) - ∑ n ∈ Icc 1 M with n ∈ A, (n : ℝ) ^ (-a)| ≤
      (M : ℝ) ^ ε * Real.sqrt (1 + ∑ n ∈ Icc 1 M with n ∈ A, (n : ℝ) ^ (-a)))

include hcount in
private theorem prefix_comparison {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      prefixSize H M ≤ (M : ℝ) ^ ε * prefixMass A a M ∧
      prefixMass A a M ≤ (M : ℝ) ^ ε * prefixSize H M := by
  have hr : 0 < ε / 3 := by linarith
  filter_upwards [eventually_gt_atTop 0, hcount _ hr,
    eventually_le_nat_rpow hr 3] with M hM h ht
  have hX : 1 ≤ prefixSize H M := le_add_of_nonneg_right (by positivity)
  have hS : 1 ≤ prefixMass A a M :=
    le_add_of_nonneg_right (sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have h' : |prefixSize H M - prefixMass A a M| ≤
      (M : ℝ) ^ (ε / 3) * Real.sqrt (prefixMass A a M) := by
    simpa only [prefixSize, prefixMass, add_sub_add_left_eq_sub] using h
  obtain ⟨hu, hl⟩ := sqrt_error_comparison hX hS (by linarith) h'
  have hc : 3 * ((M : ℝ) ^ (ε / 3)) ^ 2 ≤ (M : ℝ) ^ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) ?_
    rw [sq, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    exact le_of_eq (congrArg (fun x : ℝ => (M : ℝ) ^ x) (by ring))
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right hc (by linarith)),
    hl.trans (mul_le_mul_of_nonneg_right hc (by linarith))⟩

include ha hcount

private theorem eventually_logCount_le_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, logCount A M ≤ logCount H M + (a + ε) := by
  filter_upwards [eventually_gt_atTop 1, prefix_comparison hcount hε] with M hM h
  apply (logCount_le_iff hM).mpr
  have hH : prefixSize H M ≤ (M : ℝ) ^ logCount H M := (logCount_le_iff hM).mp le_rfl
  calc
    prefixSize A M ≤ (M : ℝ) ^ a * prefixMass A a M := prefixSize_le_mass A ha hM.le
    _ ≤ (M : ℝ) ^ a * ((M : ℝ) ^ ε * (M : ℝ) ^ logCount H M) :=
      mul_le_mul_of_nonneg_left
        (h.2.trans (mul_le_mul_of_nonneg_left hH (by positivity))) (by positivity)
    _ = (M : ℝ) ^ (logCount H M + (a + ε)) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      ring

/-- The upper mass dimension drops by `a`, with a floor at zero. -/
theorem limsup_logCount_eq :
    limsup (logCount H) atTop = max (limsup (logCount A) atTop - a) 0 := by
  apply le_antisymm
  · refine (limsup_le_iff' (isCoboundedUnder_le_of_le atTop (logCount_nonneg H))
      (isBoundedUnder_logCount H)).mpr ?_
    intro y hy
    obtain ⟨b, hb, hby⟩ := exists_between hy
    filter_upwards [eventually_gt_atTop 1, prefixMass_upper hb,
      prefix_comparison hcount (sub_pos.mpr hby)] with M hM hS h
    apply (logCount_le_iff hM).mpr
    refine h.1.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_)
    rw [← Real.rpow_add (by positivity), sub_add_cancel]
  · refine max_le ?_ (limsup_logCount_nonneg H)
    refine le_limsup_of_le (isBoundedUnder_logCount H) fun b hb => ?_
    by_contra! hlt
    obtain ⟨t, hbt, ht⟩ := exists_between hlt
    have hd : limsup (logCount A) atTop ≤ t + a := by
      refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (logCount_nonneg A)) ?_
      filter_upwards [hb, eventually_logCount_le_add ha hcount (sub_pos.mpr hbt)] with M hM h
      linarith
    linarith

/-- When `A` has a mass dimension, the same formula gives the actual limit for `H`. -/
theorem tendsto_logCount {d : ℝ} (hd : Tendsto (logCount A) atTop (𝓝 d)) :
    Tendsto (logCount H) atTop (𝓝 (max (d - a) 0)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    rcases lt_max_iff.mp hy with hy | hy
    · obtain ⟨t, hyt, ht⟩ := exists_between hy
      filter_upwards [hd.eventually_const_lt (show t + a < d by linarith),
        eventually_logCount_le_add ha hcount (sub_pos.mpr hyt)] with M hM h
      linarith
    · exact Eventually.of_forall fun M => hy.trans_le (logCount_nonneg H M)
  · intro y hy
    refine eventually_lt_of_limsup_lt ?_ (isBoundedUnder_logCount H)
    rwa [limsup_logCount_eq ha hcount, hd.limsup_eq]

end ST
