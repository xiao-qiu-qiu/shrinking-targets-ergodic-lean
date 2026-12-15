import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite second moment for the number of prime divisors, centered at its mean. -/

open Finset

namespace ST.Divisor

noncomputable section

/-- Parameterize the multiples of `d` in a complete period, including zero. -/
lemma sum_multiples {d N : ℕ} (hd : 0 < d) (hdN : d ∣ N) (f : ℕ → ℝ) :
    ∑ k ∈ (range N).filter (d ∣ ·), f k = ∑ t ∈ range (N / d), f (d * t) := by
  refine sum_bij' (fun k _ => k / d) (fun t _ => d * t) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk, hdk⟩ := mem_filter.mp hk
    rw [mem_range, ← Nat.mul_lt_mul_left hd, Nat.mul_div_cancel' hdk, Nat.mul_div_cancel' hdN]
    exact mem_range.mp hk
  · intro t ht
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
    simpa only [Nat.mul_div_cancel' hdN] using (Nat.mul_lt_mul_left hd).mpr (mem_range.mp ht)
  · exact fun k hk => Nat.mul_div_cancel' (mem_filter.mp hk).2
  · exact fun t _ => Nat.mul_div_cancel_left t hd
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

def harmonic (P : Finset Nat.Primes) : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℕ)

lemma harmonic_nonneg (P : Finset Nat.Primes) : 0 ≤ harmonic P :=
  sum_nonneg fun _ _ => by positivity

lemma harmonic_mono {P Q : Finset Nat.Primes} (h : P ⊆ Q) : harmonic P ≤ harmonic Q :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma exists_harmonic_gt (A : ℝ) : ∃ P, A < harmonic P := by
  by_contra! h
  exact Nat.Primes.not_summable_one_div
    (summable_of_sum_le (fun p => by change (0 : ℝ) ≤ 1 / (p : ℕ); positivity) h)

def centered (p : Nat.Primes) (k : ℕ) : ℝ :=
  (if (p : ℕ) ∣ k then 1 else 0) - (1 : ℝ) / (p : ℕ)

def deviation (P : Finset Nat.Primes) (k : ℕ) : ℝ := ∑ p ∈ P, centered p k

lemma centered_sum (p : Nat.Primes) {N : ℕ} (hp : (p : ℕ) ∣ N) :
    ∑ k ∈ range N, centered p k = 0 := by
  have hp0 : 0 < (p : ℕ) := p.property.pos
  unfold centered
  rw [sum_sub_distrib, ← sum_filter, sum_multiples hp0 hp]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_div hp (by positivity : (p : ℝ) ≠ 0)]
  ring

lemma centered_corr (p q : Nat.Primes) {N : ℕ} (hp : (p : ℕ) ∣ N) (hq : (q : ℕ) ∣ N) :
    ∑ k ∈ range N, centered p k * centered q k ≤
      if p = q then (N : ℝ) * (1 / (p : ℕ)) else 0 := by
  have hp0 : 0 < (p : ℕ) := p.property.pos
  have expand (k : ℕ) : centered p k * centered q k =
      (if (p : ℕ) ∣ k then centered q k else 0) - (1 / (p : ℝ)) * centered q k := by
    unfold centered
    rw [sub_mul, ite_mul, one_mul, zero_mul]
  simp_rw [expand]
  rw [sum_sub_distrib, ← mul_sum, centered_sum q hq, mul_zero, sub_zero,
    ← sum_filter, sum_multiples hp0 hp]
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl]
    calc
      _ ≤ ∑ _t ∈ range (N / (p : ℕ)), (1 : ℝ) := by
        apply sum_le_sum
        intro t _
        rw [centered, ite_eq_left (dvd_mul_right _ _)]
        exact sub_le_self _ (by positivity)
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_div hp (by positivity)]
        ring
  · have hc := (Nat.coprime_primes p.property q.property).mpr
      (show (p : ℕ) ≠ (q : ℕ) from fun h => he (Subtype.ext h))
    have hq' := (Nat.dvd_div_iff_mul_dvd hp).mpr (hc.mul_dvd_of_dvd_of_dvd hp hq)
    have hqp : ¬ (q : ℕ) ∣ (p : ℕ) := q.property.coprime_iff_not_dvd.mp hc.symm
    have hmul (t : ℕ) : centered q ((p : ℕ) * t) = centered q t := by
      simp only [centered, q.property.dvd_mul, hqp, false_or]
    simp_rw [hmul, centered_sum q hq', ite_eq_right he]
    exact le_rfl

lemma variance (P : Finset Nat.Primes) {N : ℕ} (hN : ∀ p ∈ P, (p : ℕ) ∣ N) :
    ∑ k ∈ range N, deviation P k ^ 2 ≤ (N : ℝ) * harmonic P := by
  simp only [deviation, sq, sum_mul_sum]
  rw [sum_comm, harmonic, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ P, if p = q then (N : ℝ) * (1 / (p : ℕ)) else 0 :=
      sum_le_sum fun q hq => centered_corr p q (hN p hp) (hN q hq)
    _ = _ := by rw [sum_ite_eq, ite_eq_left hp]

def residual (P : Finset Nat.Primes) (d : ℕ) : Finset Nat.Primes :=
  P.filter fun p => ¬ (p : ℕ) ∣ d

/-- Conditioning on `d ∣ k` leaves a centered fluctuation from primes not dividing `d`.
Each prime dividing `d` contributes a shift of at least half a unit. -/
lemma drift (P : Finset Nat.Primes) (d t : ℕ) :
    harmonic P ≤ 2 * (deviation P (d * t) - deviation (residual P d) t) - deviation P d := by
  unfold harmonic deviation residual
  rw [sum_filter, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  by_cases h : (p : ℕ) ∣ d
  · have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
    have hhalf : (1 : ℝ) / (p : ℕ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hp
    simp only [centered, p.property.dvd_mul, h, true_or, not_true_eq_false, ite_true, ite_false]
    linarith
  · simp only [centered, p.property.dvd_mul, h, false_or, not_false_eq_true, ite_true, ite_false]
    exact le_of_eq (by ring)

lemma drift_sq (P : Finset Nat.Primes) (d t : ℕ) :
    harmonic P ^ 2 ≤ 9 * (deviation P (d * t) ^ 2 +
      (deviation P d ^ 2 + deviation (residual P d) t ^ 2)) := by
  refine (pow_le_pow_left₀ (harmonic_nonneg P) (drift P d t) 2).trans ?_
  generalize deviation P (d * t) = x
  generalize deviation P d = y
  generalize deviation (residual P d) t = z
  linarith only [sq_nonneg (x + 2*y), sq_nonneg (2*x + 2*z), sq_nonneg (2*y - z)]

end

end ST.Divisor
