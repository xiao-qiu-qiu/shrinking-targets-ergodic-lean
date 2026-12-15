import STGapGrowth
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The Fourier cutoff for Theorem 3. The cutoff `√(u N)` works simultaneously
for every index and every distinct pair in the shell. -/

open Filter Finset MeasureTheory

namespace ST

variable {u : ℕ → ℝ} {δ c : ℝ}
    (hd : 0 ≤ δ) (hd1 : δ < 1) (hc : 0 < c)
    (hu : ∀ n, 1 ≤ n → 0 < u n)
    (hg : ∀ n : ℕ, 1 ≤ n → 1 + c * (n : ℝ) ^ (-δ) ≤ u (n + 1) / u n)

include hd hd1 hc hu hg in
private lemma gap_pow_le_sqrt (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ A ≤ Real.sqrt (u N) := by
  filter_upwards [gap_pow_le hd hd1 hc hu hg (A * 2)] with N h
  apply Real.le_sqrt_of_sq_le
  rwa [← pow_mul]

variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∃ C : ℝ, ∀ t : ℝ,
      ‖∫ y, (Real.fourierChar (-(t * y)) : ℂ) ∂ν‖ ≤
        C * (Real.log (2 + |t|)) ^ (-((1 + a) / (1 - δ))))

include hν in
private lemma gap_fourier_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖∫ y, (Real.fourierChar (t * y) : ℂ) ∂ν‖ ≤
        C * (Real.log (2 + |t|)) ^ (-((1 + a) / (1 - δ))) := by
  obtain ⟨C, hC⟩ := hν
  refine ⟨C, ?_, fun t => ?_⟩
  · have h0 : 1 ≤ C * (Real.log 2) ^ (-((1 + a) / (1 - δ))) := by
      simpa using hC 0
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact pos_of_mul_pos_left (zero_lt_one.trans_le h0) (by positivity)
  · simpa only [neg_mul, neg_neg, abs_neg] using hC (-t)

include hd hd1 hc hu hg hν

private lemma gap_fourier_tail (ha' : a ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, Real.sqrt (u N) < |t| →
      ‖∫ y, (Real.fourierChar (t * y) : ℂ) ∂ν‖ ≤ (N : ℝ) ^ (-1 - a + ε) := by
  obtain ⟨K, hK, hlog⟩ := gap_log_growth hd hd1 hc hu hg
  obtain ⟨C, hC, hbound⟩ := gap_fourier_bound hν
  let q := (1 + a) / (1 - δ)
  have hden := sub_pos.mpr hd1
  have hq : 0 < q := div_pos (add_pos zero_lt_one ha'.1) hden
  have he : (1 - δ) * (-q) = -1 - a := by
    unfold q
    field_simp
    ring
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog,
    ht.eventually (eventually_ge_atTop (C * (K / 2) ^ (-q)))] with N hN hlogN hconst
  intro t ht'
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlow : K / 2 * (N : ℝ) ^ (1 - δ) ≤ Real.log (2 + |t|) := by
    refine le_trans ?_ (Real.log_le_log (Real.sqrt_pos.mpr (hu N hN))
      (show Real.sqrt (u N) ≤ 2 + |t| by linarith))
    rw [Real.log_sqrt (hu N hN).le]
    linarith
  calc
    _ ≤ C * Real.log (2 + |t|) ^ (-q) := hbound t
    _ ≤ C * (K / 2 * (N : ℝ) ^ (1 - δ)) ^ (-q) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by positivity) hlow (neg_nonpos.mpr hq.le)) hC.le
    _ = C * (K / 2) ^ (-q) * (N : ℝ) ^ (-1 - a) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hpos.le, he, mul_assoc]
    _ ≤ (N : ℝ) ^ ε * (N : ℝ) ^ (-1 - a) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = _ := by rw [mul_comm, ← Real.rpow_add hpos]

include ha ha1 in
/-- The simultaneous shell threshold from the sublacunary gap and logarithmic
Fourier decay, with the Fourier sign used by the positive frequencies. -/
theorem gap_fourier_threshold (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ T : ℝ, 0 < T ∧
      (∀ i ∈ Ico N (2 * N), T * (N : ℝ) ^ A ≤ u i) ∧
      (∀ i ∈ Ico N (2 * N), ∀ j ∈ Ico N (2 * N), i ≠ j → 2 * T < |u i - u j|) ∧
      (∀ t : ℝ, T < |t| →
        ‖∫ y, (Real.fourierChar (t * y) : ℂ) ∂ν‖ ≤ (N : ℝ) ^ (-1 - a + ε)) := by
  filter_upwards [eventually_gt_atTop 2, gap_pow_le_sqrt hd hd1 hc hu hg A,
    gap_pow_le_sqrt hd hd1 hc hu hg 3, gap_shell_separation hd hd1 hc hu hg,
    gap_fourier_tail hd hd1 hc hu hg hν ⟨ha, ha1⟩ hε] with N hN hA h3 hsep htail
  have hN' : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < N := by exact_mod_cast hN
  have hpos := hu N hN'
  have hs := Real.sqrt_pos.mpr hpos
  refine ⟨Real.sqrt (u N), hs, ?_, ?_, htail⟩
  · intro i hi
    calc
      _ ≤ Real.sqrt (u N) * Real.sqrt (u N) := mul_le_mul_of_nonneg_left hA hs.le
      _ = u N := Real.mul_self_sqrt hpos.le
      _ ≤ u i := gap_mono hc hu hg hN' (mem_Ico.mp hi).1
  · intro i hi j hj hij
    refine lt_trans ?_ (hsep i hi j hj hij)
    have hNp : 0 < (N : ℝ) := by linarith
    rw [lt_div_iff₀ (by positivity)]
    calc
      _ = 2 * (N : ℝ) ^ 2 * Real.sqrt (u N) := by ring
      _ < (N : ℝ) ^ 3 * Real.sqrt (u N) := by
        apply mul_lt_mul_of_pos_right _ hs
        rw [pow_succ (N : ℝ) 2, mul_comm ((N : ℝ) ^ 2)]
        exact mul_lt_mul_of_pos_right hN2 (by positivity)
      _ ≤ Real.sqrt (u N) * Real.sqrt (u N) := mul_le_mul_of_nonneg_right h3 hs.le
      _ = u N := Real.mul_self_sqrt hpos.le

end ST
