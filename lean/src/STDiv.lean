import STDivLow

/-! The divisor-interval lemma and disjoint dyadic bins of arbitrarily large total mass. -/

open Finset

namespace ST

namespace Divisor

noncomputable section

def weight (M k s : ℕ) : ℝ :=
  if 2^s ≤ wDiv M k ∧ wDiv M k < 2^(s+1) then (2 : ℝ)^s else 0

lemma weight_nonneg (M k s : ℕ) : 0 ≤ weight M k s := by
  unfold weight
  split <;> positivity

lemma sum_weight (M L s : ℕ) (hL : 0 < L) :
    ∑ k ∈ range L, weight M k s = (L : ℝ) * beta M L s := by
  unfold weight beta bin
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  field_simp

lemma dyadic_cover (M k a : ℕ) :
    (wDiv M k : ℝ) ≤ low M (2^a) k + 2 * ∑ s ∈ Icc a M, weight M k s := by
  unfold low
  by_cases h : wDiv M k < 2^a
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (sum_nonneg fun s _ => weight_nonneg M k s))
  rw [ite_eq_right h, zero_add]
  have hw : 0 < wDiv M k := lt_of_lt_of_le (by positivity) (le_of_not_gt h)
  have hwM : wDiv M k ≤ M := by
    unfold wDiv
    exact (card_filter_le _ _).trans (card_interval M).le
  let s := Nat.log 2 (wDiv M k)
  have hs : s ∈ Icc a M := mem_Icc.mpr
    ⟨Nat.le_log_of_pow_le (by decide) (le_of_not_gt h), (Nat.log_le_self _ _).trans hwM⟩
  have hs₁ : 2^s ≤ wDiv M k := Nat.pow_log_le_self 2 hw.ne'
  have hs₂ : wDiv M k < 2^(s+1) := Nat.lt_pow_succ_log_self (by decide) _
  calc
    _ ≤ 2 * weight M k s := by
      rw [weight, ite_eq_left ⟨hs₁, hs₂⟩, mul_comm, ← pow_succ]
      exact_mod_cast hs₂.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (single_le_sum (fun i _ => weight_nonneg M k i) hs) (by norm_num)

lemma tail_mass {M L a : ℕ} (hM : 0 < M) (hL : 0 < L) (hd : ∀ d ∈ Ioc M (2 * M), d ∣ L)
    (hlow : ∑ k ∈ range L, low M (2^a) k ≤ (L : ℝ) / 4) :
    (1 : ℝ) / 8 ≤ ∑ s ∈ Icc a M, beta M L s := by
  have h := (first_moment hM hd).trans (sum_le_sum (fun k _ => dyadic_cover M k a))
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := range L) (t := Icc a M)] at h
  simp_rw [fun s => sum_weight M L s hL] at h
  rw [← mul_sum] at h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < L by positivity)
  linarith only [h, hlow]

end

end Divisor

open Divisor

/-- Above every starting index, arbitrarily large `M` give at least `1/8` of dyadic mass. -/
theorem divisor_tail (a M₀ : ℕ) :
    ∃ M L : ℕ, M₀ < M ∧ 0 < L ∧ (∀ d ∈ Ioc M (2 * M), d ∣ L) ∧
      (1 : ℝ) / 8 ≤ ∑ s ∈ Icc a M, beta M L s := by
  obtain ⟨P, hP⟩ := exists_harmonic_gt (36 * (((2^a : ℕ) : ℝ) + 4))
  let Q := ∏ p ∈ P, (p : ℕ)
  let M := Q * (M₀ + 1)
  let L := (2 * M).factorial * M
  have hQ : 0 < Q := prod_pos fun p _ => p.property.pos
  have hbig : M₀ < M := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hQ)
  have hM := Nat.zero_lt_of_lt hbig
  have hL : 0 < L := Nat.mul_pos (Nat.factorial_pos _) hM
  have hp : ∀ p ∈ P, (p : ℕ) ∣ M := fun p h =>
    dvd_trans (dvd_prod_of_mem (fun q : Nat.Primes => (q : ℕ)) h) (dvd_mul_right Q _)
  have hperiod : ∀ d ∈ Ioc M (2 * M), d * M ∣ L := by
    intro d hd
    obtain ⟨hd₁, hd₂⟩ := mem_Ioc.mp hd
    exact Nat.mul_dvd_mul_right (Nat.dvd_factorial (hM.trans hd₁) hd₂) M
  have hd : ∀ d ∈ Ioc M (2 * M), d ∣ L := fun d h =>
    dvd_trans (dvd_mul_right d M) (hperiod d h)
  exact ⟨M, L, hbig, hL, hd, tail_mass hM hL hd
    (low_sum P hM hp (dvd_mul_left M _) hperiod hP)⟩

private lemma bins_by_rounds (n : ℕ) :
    ∃ (S : Finset ℕ) (M L : ℕ → ℕ),
      (∀ s ∈ S, 0 < M s ∧ 0 < L s ∧ (∀ d ∈ Ioc (M s) (2*M s), d ∣ L s) ∧
        0 < beta (M s) (L s) s) ∧
      (n : ℝ) / 8 ≤ ∑ s ∈ S, beta (M s) (L s) s := by
  induction n with
  | zero => exact ⟨∅, fun _ => 0, fun _ => 0, by simp⟩
  | succ n ih =>
    obtain ⟨S, M, L, hS, hmass⟩ := ih
    let a := S.sup id + 1
    obtain ⟨m, l, hm, hl, hd, htail⟩ := divisor_tail a 0
    let U := (Icc a m).filter fun s => 0 < beta m l s
    have hdis : Disjoint S U := by
      refine disjoint_left.mpr fun s hs hu => ?_
      have hlo : a ≤ s := (mem_Icc.mp (mem_filter.mp hu).1).1
      have hhi : s ≤ S.sup id := le_sup (f := id) hs
      exact (Nat.not_succ_le_self _ (hlo.trans hhi))
    have hU : ∑ s ∈ U, beta m l s = ∑ s ∈ Icc a m, beta m l s := by
      apply sum_filter_of_ne
      intro s _ hne
      have hnn : 0 ≤ beta m l s := by unfold beta; positivity
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    let M' := fun s => if s ∈ S then M s else m
    let L' := fun s => if s ∈ S then L s else l
    refine ⟨S ∪ U, M', L', ?_, ?_⟩
    · intro s hs
      rcases mem_union.mp hs with h | h
      · simpa only [M', L', ite_eq_left h] using hS s h
      · have hnot := disjoint_right.mp hdis h
        simp only [M', L', ite_eq_right hnot]
        exact ⟨hm, hl, hd, (mem_filter.mp h).2⟩
    · rw [sum_union hdis]
      have hold : ∑ s ∈ S, beta (M' s) (L' s) s = ∑ s ∈ S, beta (M s) (L s) s := by
        exact sum_congr rfl fun s hs => by simp only [M', L', ite_eq_left hs]
      have hnew : ∑ s ∈ U, beta (M' s) (L' s) s = ∑ s ∈ U, beta m l s := by
        exact sum_congr rfl fun s hs => by
          simp only [M', L', ite_eq_right (disjoint_right.mp hdis hs)]
      rw [hold, hnew, hU, Nat.cast_succ, add_div]
      exact add_le_add hmass htail

/-- Distinct positive bins with their own common multiples and arbitrarily large total mass. -/
theorem large_bins (R : ℝ) :
    ∃ (S : Finset ℕ) (M L : ℕ → ℕ),
      (∀ s ∈ S, 0 < M s ∧ 0 < L s ∧ (∀ d ∈ Finset.Ioc (M s) (2*M s), d ∣ L s) ∧
        0 < beta (M s) (L s) s) ∧
      R ≤ ∑ s ∈ S, beta (M s) (L s) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * R)
  obtain ⟨S, M, L, hS, hmass⟩ := bins_by_rounds n
  exact ⟨S, M, L, hS, le_trans (by linarith only [hn]) hmass⟩

end ST
