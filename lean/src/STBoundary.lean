import STApprox

/-! A shorter Dirichlet sum detects a neighbourhood of each cut. This
works for arbitrary parameter measures, including singular ones. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace ST

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def point (u y : ℝ) : Tor := ↑(u*y)

@[fun_prop] lemma cont_point (u : ℝ) : Continuous (point u) :=
  (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)

lemma int_small {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → V} (hm : Measurable f) {c : ℝ}
    (h : ∀ x, ‖f x‖ ≤ c) : Integrable f μ :=
  (integrable_const c).mono' hm.aestronglyMeasurable (ae_of_all _ h)

lemma int_e (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun y => e (t*y)) ν :=
  int_small (by fun_prop) (c := 1) (fun _ => (norm_e _).le)

lemma int_wave (u : ℝ) (h : ℕ) (z : Tor) :
    Integrable (fun y => wave h (point u y - z)) ν :=
  int_small (by fun_prop) (c := 1) (fun _ => (norm_wave _ _).le)

lemma int_dir_sq (u : ℝ) (H : ℕ) (z : Tor) :
    Integrable (fun y => ‖dir H (point u y - z)‖ ^ 2) ν := by
  apply int_small (by fun_prop) (c := (H:ℝ)^2)
  intro y
  rw [Real.norm_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
  simp

lemma dir_mean {u q : ℝ} (H : ℕ) (z : Tor)
    (hf : ∀ h : ℕ, 0 < h → ‖∫ y, e ((h:ℝ)*u*y) ∂ν‖ ≤ q) :
    (∫ y, ‖dir H (point u y - z)‖^2 ∂ν) ≤ (H:ℝ) + 2 * H^2 * q := by
  have hi (h : ℕ) (_ : h ∈ Icc 1 H) :
      Integrable (fun y => ((H:ℝ) - h) * (wave h (point u y - z)).re) ν :=
    (int_wave u h z).re.const_mul _
  have ht (h : ℕ) (hh : h ∈ Icc 1 H) :
      (∫ y, ((H:ℝ)-h) * (wave h (point u y - z)).re ∂ν) ≤ (H:ℝ) * q := by
    rw [integral_const_mul, show (∫ y, (wave h (point u y - z)).re ∂ν) =
      (∫ y, wave h (point u y - z) ∂ν).re from integral_re (int_wave u h z)]
    refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      (sub_nonneg.mpr (Nat.cast_le.mpr (mem_Icc.mp hh).2))).trans ?_
    simp_rw [wave_sub, point, wave_coe, ← mul_assoc]
    rw [integral_mul_const, norm_mul, RCLike.norm_conj, norm_wave, mul_one]
    exact mul_le_mul (sub_le_self _ (by positivity)) (hf h (mem_Icc.mp hh).1)
      (norm_nonneg _) (by positivity)
  simp_rw [dir_sq]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ hi).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ hi]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (sum_le_sum ht) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma strips_prob {u q r : ℝ} {H : ℕ} (hH : 0 < H)
    (hr : 16 * (H:ℝ) * r ≤ 1) (E : Finset Tor)
    (hf : ∀ h : ℕ, 0 < h → ‖∫ y, e ((h:ℝ)*u*y) ∂ν‖ ≤ q) :
    ν.real (point u ⁻¹' strips E r) ≤ E.card * (4 / (H:ℝ) + 8*q) := by
  unfold strips
  simp only [Set.preimage_iUnion]
  rw [← nsmul_eq_mul, ← sum_const]
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun z _ => ?_)
  let B := point u ⁻¹' Metric.closedBall z r
  have hm : MeasurableSet B := measurableSet_closedBall.preimage (cont_point u).measurable
  have h (y : ℝ) : B.indicator (fun _ => (H:ℝ)^2) y ≤ 4 * ‖dir H (point u y-z)‖^2 := by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      apply dir_near
      rw [← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) (by positivity)).trans hr
    · rw [Set.indicator_of_notMem hy]
      positivity
  have h1 := integral_mono ((integrable_const _).indicator hm)
    ((int_dir_sq (ν := ν) u H z).const_mul 4) h
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, integral_const_mul] at h1
  apply (mul_le_mul_iff_left₀ (show 0 < (H:ℝ)^2 by positivity)).mp
  refine h1.trans ((mul_le_mul_of_nonneg_left (dir_mean H z hf) (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  exact le_of_eq (by field_simp; ring)

lemma int_bit (u : ℝ) {S : Set Tor} (hm : MeasurableSet S) :
    Integrable (fun y => bit S (point u y)) ν :=
  int_small ((measurable_bit hm).comp (cont_point u).measurable) (c := 1) fun y => by
    change ‖bit S (point u y)‖ ≤ 1
    rcases bit_cases S (point u y) with h | h <;> simp [h]

lemma int_smooth (u : ℝ) {H : ℕ} (hH : 0 < H) (S : Set Tor) :
    Integrable (fun y => smooth H S (point u y)) ν := by
  refine int_small ((smooth_cont hH S).measurable.comp (cont_point u).measurable) (c := 1) fun y => ?_
  have hm := smooth_mem hH S (point u y)
  exact (Real.norm_of_nonneg hm.1).le.trans hm.2

lemma bit_diff_le {H : ℕ} (hH : 0 < H) (S : Set Tor) (t : Tor) :
    |bit S t - smooth H S t| ≤ 1 := by
  obtain ⟨h0,h1⟩ := smooth_mem hH S t
  rcases bit_cases S t with h | h <;> rw [h, abs_le] <;> constructor <;> linarith

lemma smooth_error_L1 {u q : ℝ} {N : ℕ} (hN : 2 ≤ N) (hq : 1 / (N:ℝ)^8 ≤ q)
    {S : Set Tor} {E : Finset Tor} (hc : Cuts S E)
    (hf : ∀ h : ℕ, 0 < h → ‖∫ y, e ((h:ℝ)*u*y) ∂ν‖ ≤ q) :
    (∫ y, |bit S (point u y) - smooth (N^40) S (point u y)| ∂ν) ≤
      (1 + 12 * (E.card:ℝ)) * q := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < N := by linarith
  have hH : 0 < N^40 := by positivity
  let r := 1 / (N:ℝ)^12
  let B := point u ⁻¹' strips E r
  have hm : MeasurableSet B := (measurable_strips E r).preimage (cont_point u).measurable
  have hq' : 0 ≤ q := le_trans (by positivity) hq
  have hr : 16 * ((N^8:ℕ):ℝ) * r ≤ 1 := by
    unfold r
    push_cast
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 4
    field_simp
    linarith
  have hprob := strips_prob (by positivity) hr E hf
  push_cast at hprob
  have hb (y : ℝ) : |bit S (point u y) - smooth (N^40) S (point u y)| ≤
      q + B.indicator (fun _ => 1) y := by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      exact (bit_diff_le hH _ _).trans (le_add_of_nonneg_left hq')
    rw [Set.indicator_of_notMem hy, add_zero]
    refine (smooth_err hc hH (r := r) (by unfold r; positivity) hy).trans (le_trans ?_ hq)
    unfold r
    push_cast
    rw [show (1 / (N:ℝ)^12)^2 * (N:ℝ)^40 = (N:ℝ)^16 by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  have hi := ((int_bit (ν := ν) u hc.measurable).sub (int_smooth u hH S)).abs
  have h := integral_mono hi ((integrable_const q).add ((integrable_const 1).indicator hm)) hb
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add (integrable_const q) ((integrable_const 1).indicator hm), integral_const,
    probReal_univ, one_smul, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at h
  refine h.trans ?_
  rw [add_mul, one_mul, mul_comm 12, mul_assoc]
  refine add_le_add le_rfl (hprob.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [div_eq_mul_inv] at hq ⊢
  linarith

end ST
