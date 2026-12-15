import STDivVariance
import Mathlib.Tactic.FieldSimp

/-! Bounding the first moment contributed by small divisor multiplicities. -/

open Finset

namespace ST

def wDiv (M k : ℕ) := ((Finset.Ioc M (2*M)).filter (· ∣ k)).card

def bin (M L s : ℕ) := (Finset.range L).filter
  (fun k => 2^s ≤ wDiv M k ∧ wDiv M k < 2^(s+1))

noncomputable def beta (M L s : ℕ) : ℝ := (2:ℝ)^s * (bin M L s).card / L

namespace Divisor

noncomputable section

lemma card_interval (M : ℕ) : (Ioc M (2 * M)).card = M := by
  rw [Nat.card_Ioc]
  omega

lemma sum_divisors {M L : ℕ} (hL : ∀ d ∈ Ioc M (2 * M), d ∣ L) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ range L, ∑ d ∈ (Ioc M (2 * M)).filter (· ∣ k), f d k =
      ∑ d ∈ Ioc M (2 * M), ∑ t ∈ range (L / d), f d (d * t) := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd0 := Nat.zero_lt_of_lt (mem_Ioc.mp hd).1
  rw [← sum_filter, sum_multiples hd0 (hL d hd)]

lemma first_moment {M L : ℕ} (hM : 0 < M) (hL : ∀ d ∈ Ioc M (2 * M), d ∣ L) :
    (L : ℝ) / 2 ≤ ∑ k ∈ range L, (wDiv M k : ℝ) := by
  calc
    _ = ∑ _d ∈ Ioc M (2 * M), (L : ℝ) / (2 * M) := by
      rw [sum_const, card_interval, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ d ∈ Ioc M (2 * M), ∑ _t ∈ range (L / d), (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdm, hd2⟩ := mem_Ioc.mp hd
      have hd0 := hM.trans hdm
      rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_div (hL d hd) (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hd2)
    _ = _ := by
      rw [← sum_divisors hL (fun _ _ => 1)]
      simp only [sum_const, nsmul_eq_mul, mul_one, wDiv]

def low (M T k : ℕ) : ℝ := if wDiv M k < T then (wDiv M k : ℝ) else 0

def fluctuation (P : Finset Nat.Primes) (d k : ℕ) : ℝ :=
  deviation P d ^ 2 + deviation (residual P d) (k / d) ^ 2

/-- For low multiplicities the common deviation of `k` is paid at most `T` times. -/
lemma low_pointwise (P : Finset Nat.Primes) (M T k : ℕ) :
    harmonic P ^ 2 * low M T k ≤ 9 * ((T : ℝ) * deviation P k ^ 2 +
      ∑ d ∈ (Ioc M (2 * M)).filter (· ∣ k), fluctuation P d k) := by
  unfold low
  split
  next h =>
    calc
      _ = ∑ _d ∈ (Ioc M (2 * M)).filter (· ∣ k), harmonic P ^ 2 := by
        rw [sum_const, nsmul_eq_mul, mul_comm, wDiv]
      _ ≤ ∑ d ∈ (Ioc M (2 * M)).filter (· ∣ k),
            9 * (deviation P k ^ 2 + fluctuation P d k) := by
        apply sum_le_sum
        intro d hd
        have hdt := drift_sq P d (k / d)
        rw [Nat.mul_div_cancel' (mem_filter.mp hd).2] at hdt
        exact hdt
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
        have hcast : (wDiv M k : ℝ) ≤ T := by exact_mod_cast h.le
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_right hcast (sq_nonneg _)) _) (by norm_num)
  next =>
    rw [mul_zero]
    have hsum : 0 ≤ ∑ d ∈ (Ioc M (2 * M)).filter (· ∣ k), fluctuation P d k :=
      sum_nonneg fun d _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    positivity

lemma fluctuation_period (P : Finset Nat.Primes) {M L d : ℕ}
    (hM : 0 < M) (hp : ∀ p ∈ P, (p : ℕ) ∣ M) (hd : M < d) (hdL : d * M ∣ L) :
    ∑ t ∈ range (L / d), fluctuation P d (d * t) ≤
      ((L : ℝ) / M) * (deviation P d ^ 2 + harmonic P) := by
  have hd0 := hM.trans hd
  have hd' : d ∣ L := dvd_trans (dvd_mul_right d M) hdL
  have hM' := (Nat.dvd_div_iff_mul_dvd hd').mpr hdL
  have hres : residual P d ⊆ P := filter_subset _ _
  have hv := variance (residual P d) (N := L / d) fun p h =>
    dvd_trans (hp p (hres h)) hM'
  have hh := harmonic_mono hres
  simp only [fluctuation, Nat.mul_div_cancel_left _ hd0, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul]
  calc
    _ ≤ ((L / d : ℕ) : ℝ) * (deviation P d ^ 2 + harmonic P) := by
      rw [mul_add]
      exact add_le_add_right (hv.trans (mul_le_mul_of_nonneg_left hh (by positivity))) _
    _ ≤ _ := by
      rw [Nat.cast_div hd' (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hd.le))
        (add_nonneg (sq_nonneg _) (harmonic_nonneg _))

lemma fluctuation_sum (P : Finset Nat.Primes) {M L : ℕ}
    (hM : 0 < M) (hp : ∀ p ∈ P, (p : ℕ) ∣ M) (hL : ∀ d ∈ Ioc M (2 * M), d * M ∣ L) :
    ∑ k ∈ range L, ∑ d ∈ (Ioc M (2 * M)).filter (· ∣ k), fluctuation P d k ≤
      4 * (L : ℝ) * harmonic P := by
  have hdiv : ∀ d ∈ Ioc M (2 * M), d ∣ L :=
    fun d hd => dvd_trans (dvd_mul_right d M) (hL d hd)
  have hsub : Ioc M (2 * M) ⊆ range (3 * M) := by
    intro d hd
    rw [mem_Ioc] at hd
    rw [mem_range]
    omega
  have hv : ∑ d ∈ Ioc M (2 * M), deviation P d ^ 2 ≤ ((3 * M : ℕ) : ℝ) * harmonic P :=
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans
      (variance P fun p h => dvd_mul_of_dvd_right (hp p h) 3)
  rw [sum_divisors hdiv]
  calc
    _ ≤ ∑ d ∈ Ioc M (2 * M), ((L : ℝ) / M) * (deviation P d ^ 2 + harmonic P) :=
      sum_le_sum fun d hd => fluctuation_period P hM hp (mem_Ioc.mp hd).1 (hL d hd)
    _ ≤ ((L : ℝ) / M) * (((3 * M : ℕ) : ℝ) * harmonic P + M * harmonic P) := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_interval, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hv _) (by positivity)
    _ = _ := by
      push_cast
      field_simp
      ring

lemma low_sum (P : Finset Nat.Primes) {M L T : ℕ} (hM : 0 < M)
    (hp : ∀ p ∈ P, (p : ℕ) ∣ M) (hML : M ∣ L) (hL : ∀ d ∈ Ioc M (2 * M), d * M ∣ L)
    (hH : 36 * ((T : ℝ) + 4) < harmonic P) :
    ∑ k ∈ range L, low M T k ≤ (L : ℝ) / 4 := by
  have hpos : 0 < harmonic P := lt_trans (by positivity) hH
  have hv := variance P (N := L) fun p h => dvd_trans (hp p h) hML
  have hf := fluctuation_sum P hM hp hL
  apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ range L, 9 * ((T : ℝ) * deviation P k ^ 2 +
        ∑ d ∈ (Ioc M (2 * M)).filter (· ∣ k), fluctuation P d k) :=
      sum_le_sum fun k _ => low_pointwise P M T k
    _ ≤ 9 * ((T : ℝ) * (L * harmonic P) + 4 * L * harmonic P) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) hf) (by norm_num)
    _ = 36 * ((T : ℝ) + 4) * ((L : ℝ) * harmonic P / 4) := by ring
    _ ≤ harmonic P * ((L : ℝ) * harmonic P / 4) :=
      mul_le_mul_of_nonneg_right hH.le (by positivity)
    _ = _ := by ring

end

end Divisor

end ST
