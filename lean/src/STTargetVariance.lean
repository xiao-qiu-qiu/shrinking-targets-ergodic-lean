import STVariance
import Mathlib.MeasureTheory.Function.Floor

/-! Removal of smoothing, and the single-index estimate for the convergent
case of the metric theorem. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Classical
namespace ST

variable {a δ c : ℝ} {u : ℕ → ℝ} {L : ℕ} {S : ℕ → Set Tor}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma int_sum_square {B : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hm : ∀ i ∈ B, Measurable (f i)) {R : ℕ → ℝ}
    (hb : ∀ i ∈ B, ∀ y, |f i y| ≤ R i) :
    Integrable (fun y => (∑ i ∈ B, f i y)^2) ν := by
  apply int_small (c := (∑ i ∈ B, R i)^2) ((Finset.measurable_fun_sum _ hm).pow_const _)
  intro y
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => hb i hi y)) _

lemma int_sm_centered_sq (hs : Targets a L S) {N : ℕ} (hn : 1 ≤ N)
    {B : Finset ℕ} (hb : B ⊆ Ico N (2*N)) :
    Integrable (fun y => (∑ i ∈ B, (sm N u S i y - (i:ℝ)^(-a)))^2) ν := by
  have hH : 0 < N^40 := by positivity
  refine int_sum_square (f := fun i y => sm N u S i y - (i:ℝ)^(-a)) (R := fun _ => 1)
    (fun i _ => ((smooth_cont hH _).measurable.comp (cont_point _).measurable).sub
      measurable_const) ?_
  intro i hi y
  have hp := hs.size i (hn.trans (mem_Ico.mp (hb hi)).1)
  rw [← hp, sm, abs_le]
  have hv : volume.real (S i) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h0 : 0 ≤ volume.real (S i) := measureReal_nonneg
  obtain ⟨hl,hu⟩ := smooth_mem hH (S i) (point (u i) y)
  constructor <;> linarith

lemma int_error_sq (hs : Targets a L S) {N : ℕ} (hn : 1 ≤ N)
    {B : Finset ℕ} (hb : B ⊆ Ico N (2*N)) {q : ℝ}
    (hq : ∀ i ∈ Ico N (2*N), (∫ y, |hit u S i y - sm N u S i y| ∂ν) ≤ q) :
    (∫ y, (∑ i ∈ B, (hit u S i y - sm N u S i y))^2 ∂ν) ≤ B.card * (B.card*q) := by
  let f (i : ℕ) (y : ℝ) := hit u S i y - sm N u S i y
  have hH : 0 < N^40 := by positivity
  have hi (i : ℕ) (hi : i ∈ B) : Integrable (fun y => |f i y|) ν :=
    ((int_bit (u i) (hs.measurable (hn.trans (mem_Ico.mp (hb hi)).1))).sub
      (int_smooth (u i) hH (S i))).abs
  have h (y : ℝ) : (∑ i ∈ B, f i y)^2 ≤ B.card * ∑ i ∈ B, |f i y| := by
    have he : (∑ i ∈ B, f i y)^2 ≤ B.card * ∑ i ∈ B, (f i y)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun i => f i y)
    refine he.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity))
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (bit_diff_le hH _ _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_finsetSum _ hi).const_mul (B.card:ℝ)) (ae_of_all _ h)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ hi]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum fun i hi => hq i (hb hi)).trans_eq
    (by rw [sum_const, nsmul_eq_mul])) (by positivity)

lemma hit_variance (ha : 0 < a) (ha1 : a < 1) (hg : Gaps δ c u)
    (hs : Targets a L S) (hd : Decay a δ ν) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Ico N (2*N) →
      (∫ y, (∑ i ∈ B, (hit u S i y - (i:ℝ)^(-a)))^2 ∂ν) ≤ B.card * (N:ℝ)^(-a+ε) := by
  filter_upwards [smooth_variance ha ha1 hg hs hd _ (half_pos he),
    smoothing_L1 ha ha1 hg hs hd (half_pos he), eventually_ge_atTop 1,
    eventually_power (half_pos he) 4] with N hv herr hn h4
  intro B hb
  let f (i : ℕ) (y : ℝ) := hit u S i y - sm N u S i y
  let g (i : ℕ) (y : ℝ) := sm N u S i y - (i:ℝ)^(-a)
  have hH : 0 < N^40 := by positivity
  have hf : Integrable (fun y => (∑ i ∈ B, f i y)^2) ν := by
    refine int_sum_square (R := fun _ => 1) ?_ (fun _ _ _ => bit_diff_le hH _ _)
    intro i hi
    have hm := hs.measurable (hn.trans (mem_Ico.mp (hb hi)).1)
    exact ((measurable_bit hm).comp (cont_point _).measurable).sub
      ((smooth_cont hH _).measurable.comp (cont_point _).measurable)
  have hgi : Integrable (fun y => (∑ i ∈ B, g i y)^2) ν := int_sm_centered_sq hs hn hb
  have hp (y : ℝ) : (∑ i ∈ B, (hit u S i y - (i:ℝ)^(-a)))^2 ≤
      2 * ((∑ i ∈ B, f i y)^2 + (∑ i ∈ B, g i y)^2) := by
    have hx : (∑ i ∈ B, (hit u S i y - (i:ℝ)^(-a))) =
        (∑ i ∈ B, f i y) + (∑ i ∈ B, g i y) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold f g; ring
    rw [hx]
    nlinarith [sq_nonneg ((∑ i ∈ B, f i y) - (∑ i ∈ B, g i y))]
  have hn' : (0:ℝ) < N := by positivity
  have her : (∫ y, (∑ i ∈ B, f i y)^2 ∂ν) ≤ B.card * (N:ℝ)^(-a+ε/2) := by
    refine (int_error_sq hs hn hb herr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shell_card hb)) (by positivity)).trans_eq ?_
    rw [show -a+ε/2 = 1+(-1-a+ε/2) by ring, Real.rpow_add hn' 1, Real.rpow_one]
  have h := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hf.add hgi).const_mul 2)
    (ae_of_all _ hp)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hf hgi] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add her (hv B hb)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [show -a+ε = ε/2 + (-a+ε/2) by ring, Real.rpow_add hn' (ε/2) (-a+ε/2)]
  nlinarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ (B.card:ℝ)*(N:ℝ)^(-a+ε/2) by positivity)]

omit [IsProbabilityMeasure ν] in
private lemma integral_re_le_norm {f : ℝ → ℂ} (hi : Integrable f ν) :
    (∫ y, (f y).re ∂ν) ≤ ‖∫ y, f y ∂ν‖ := by
  have he : (∫ y, (f y).re ∂ν) = (∫ y, f y ∂ν).re := integral_re hi
  rw [he]
  exact Complex.re_le_norm _

private lemma single_poly (N : ℕ) (w : ℝ) (b : ℕ → ℂ) {q : ℝ}
    (hf : ∀ h : ℕ, 0 < h → ‖∫ y, e ((h:ℝ)*w*y) ∂ν‖ ≤ q) :
    (∫ y, (∑ h ∈ Icc 1 (N^40), b h * e ((h:ℝ)*(w*y))).re ∂ν) ≤
      (∑ h ∈ Icc 1 (N^40), ‖b h‖) * q := by
  simp_rw [← mul_assoc]
  have hi (h : ℕ) (_ : h ∈ Icc 1 (N^40)) :
      Integrable (fun y => b h * e ((h:ℝ)*w*y)) ν := (int_e ν _).const_mul _
  refine (integral_re_le_norm (integrable_finsetSum _ hi)).trans ?_
  rw [integral_finsetSum _ hi, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  rw [integral_const_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hf h (mem_Icc.mp hh).1) (norm_nonneg _)

lemma single_hit (ha : 0 < a) (ha1 : a < 1) (hg : Gaps δ c u)
    (hs : Targets a L S) (hd : Decay a δ ν) :
    ∀ᶠ n : ℕ in atTop, (∫ y, hit u S n y ∂ν) ≤ 2*(n:ℝ)^(-a) := by
  filter_upwards [smoothing_L1 ha ha1 hg hs hd (ε := 1/2) (by norm_num),
    gap_fourier_threshold hg.nonneg hg.lt hg.pos hg.positive hg.gap ha ha1 hd 1
      (ε := 1/4) (by norm_num), amp_sum_bound L (1/4) (by norm_num),
    eventually_power (ε := 1/2) (by norm_num) 3, eventually_ge_atTop 2] with n herr hgap hamp h3 hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by positivity
  have hmem : n ∈ Ico n (2*n) := mem_Ico.mpr ⟨le_rfl, by omega⟩
  obtain ⟨T,hT,hmin,_,hdec⟩ := hgap
  have hf (h : ℕ) (hh : 0 < h) :
      ‖∫ y, e ((h:ℝ) * u n * y) ∂ν‖ ≤ (n:ℝ)^(-1-a+1/4) := by
    apply hdec
    have h1 : T < u n := (lt_mul_of_one_lt_right hT
      (show (1:ℝ) < (n:ℝ)^1 by rw [pow_one]; linarith)).trans_le (hmin n hmem)
    exact h1.trans_le ((le_mul_of_one_le_left (hT.trans h1).le (by exact_mod_cast hh)).trans
      (le_abs_self _))
  let b := amp (n^40) (S n)
  have hb := hamp b (fun h hh => (hs.amp_le hp hh).2)
  have hmean : (∫ y, sm n u S n y ∂ν) - (n:ℝ)^(-a) ≤ 2 * (n:ℝ)^(-1-a+1/2) := by
    have heq (y : ℝ) : sm n u S n y - (n:ℝ)^(-a) =
        2 * (∑ h ∈ Icc 1 (n^40), b h * e ((h:ℝ)*(u n*y))).re := by
      rw [sm, ← hs.size n hp, smooth_expansion (by positivity)]
      simp only [point, wave_coe, b]
    have hi : Integrable (sm n u S n) ν := int_smooth _ (by positivity) _
    have hc : (∫ _ : ℝ, (n:ℝ)^(-a) ∂ν) = (n:ℝ)^(-a) := by simp
    conv_lhs => rhs; rw [← hc]
    rw [← integral_sub hi (integrable_const _)]
    simp_rw [heq]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (single_poly n (u n) b hf).trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add hnr, show 1/4+(-1-a+1/4) = -1-a+1/2 by ring]
  have hi : Integrable (hit u S n) ν := int_bit _ (hs.measurable hp)
  have hj : Integrable (sm n u S n) ν := int_smooth _ (by positivity) _
  have hle := (integral_mono (hi.sub hj) (hi.sub hj).abs
    (fun _ => le_abs_self _)).trans (herr n hmem)
  rw [integral_sub' hi hj] at hle
  have hn3 : 3 * (n:ℝ)^(-1-a+1/2) ≤ (n:ℝ)^(-a) := by
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hnr, show 1/2+(-1-a+1/2) = -a by ring]
  linarith only [hmean, hle, hn3]

theorem target_variance (ha : 0 < a) (ha1 : a < 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hc : 0 < c) (hu : ∀ n, 1 ≤ n → 0 < u n)
    (hg : ∀ n : ℕ, 1 ≤ n → 1 + c*(n:ℝ)^(-δ) ≤ u (n+1)/u n) (L : ℕ) (I : ℕ → Set ℝ)
    (hI : ∀ n, 1 ≤ n → I n ⊆ Set.Ico 0 1 ∧ volume.real (I n) = (n:ℝ)^(-a) ∧
      ∃ F : Finset (Set ℝ), F.card ≤ L ∧ (∀ J ∈ F, Set.OrdConnected J) ∧ I n = ⋃ J ∈ F, J)
    (hν : Decay a δ ν) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Ico N (2*N) →
      (∫ y, (∑ n ∈ B, ((I n).indicator (fun _ => (1:ℝ)) (Int.fract (u n*y)) -
        (n:ℝ)^(-a)))^2 ∂ν) ≤ B.card * (N:ℝ)^(-a+ε)) ∧
    (∀ᶠ n : ℕ in atTop, ν.real {y | Int.fract (u n*y) ∈ I n} ≤ 2*(n:ℝ)^(-a)) := by
  have hG : Gaps δ c u := ⟨hδ,hδ1,hc,hu,hg⟩
  have hS := targets_of_intervals a L I hI
  constructor
  · simpa only [hit_repr] using hit_variance ha ha1 hG hS hν
  filter_upwards [single_hit ha ha1 hG hS hν, eventually_ge_atTop 1] with n h hn
  obtain ⟨F,_,hF,hU⟩ := (hI n hn).2.2
  have hm : MeasurableSet (I n) := hU.symm ▸ F.measurableSet_biUnion (fun J hJ => (hF J hJ).measurableSet)
  let B := {y | Int.fract (u n*y) ∈ I n}
  have hB : MeasurableSet B := hm.preimage (measurable_id.const_mul (u n)).fract
  have he (y : ℝ) : hit u (fun n => repr01 ⁻¹' I n) n y = B.indicator (fun _ => (1:ℝ)) y := by
    simp [hit_repr, B, Set.indicator]
  simp_rw [he] at h
  rwa [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] at h

end ST
