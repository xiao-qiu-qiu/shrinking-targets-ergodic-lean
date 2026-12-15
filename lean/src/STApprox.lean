import STKernel

/-! Approximation of a target with finitely many cuts, with no convention
on which side of each jump contains its endpoint. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace ST

def bit (S : Set Tor) (t : Tor) : ℝ := S.indicator (fun _ => 1) t

lemma bit_cases (S : Set Tor) (t : Tor) : bit S t = 0 ∨ bit S t = 1 := by
  by_cases h : t ∈ S <;> simp [bit, h]

lemma measurable_bit {S : Set Tor} (hm : MeasurableSet S) : Measurable (bit S) :=
  measurable_const.indicator hm

def coeff (S : Set Tor) (h : ℕ) : ℂ := ∫ t in S, conj (wave h t)

lemma coeff_vol (S : Set Tor) (h : ℕ) : ‖coeff S h‖ ≤ volume.real S := by
  simpa only [coeff, one_mul] using norm_setIntegral_le_of_norm_le_const
    (f := fun t => conj (wave h t)) (C := 1) (measure_lt_top volume S)
    (fun t _ => by simp)

private lemma cut_size {S : Set Tor} {E : Finset Tor} (hc : Cuts S E)
    {f : Tor → ℂ} (hf : ∀ y, ‖f y‖ = 1)
    {d : Tor} {r : ℝ} (hd : ‖d‖ ≤ r) (he : ∀ x, f (x+d) = -f x) (x : Tor) :
    ‖S.indicator f x + S.indicator f (x+d)‖ ≤
      (strips E r).indicator (fun _ => (2:ℝ)) x := by
  by_cases hx : x ∈ strips E r
  · rw [Set.indicator_of_mem hx]
    have h1 (y : Tor) : ‖S.indicator f y‖ ≤ 1 := by
      by_cases hy : y ∈ S <;> simp [hy, hf]
    exact (norm_add_le _ _).trans ((add_le_add (h1 x) (h1 _)).trans (by norm_num))
  have hj : x ∈ S ↔ x+d ∈ S := by
    by_contra hne
    obtain ⟨z,hz,hz'⟩ := hc.cross _ _ hne
    rw [dist_self_add_right] at hz'
    exact hx (Set.mem_iUnion₂.mpr ⟨z,hz,Metric.mem_closedBall.mpr (hz'.trans hd)⟩)
  rw [Set.indicator_of_notMem hx]
  by_cases hj' : x ∈ S
  · rw [Set.indicator_of_mem hj', Set.indicator_of_mem (hj.mp hj'), he, add_neg_cancel, norm_zero]
  · rw [Set.indicator_of_notMem hj', Set.indicator_of_notMem (mt hj.mpr hj'), add_zero, norm_zero]

private lemma translate_integral (d : Tor) {g : Tor → ℂ} (hi : Integrable g volume) :
    2 * ‖∫ x, g x‖ = ‖∫ x, g x + g (x+d)‖ := by
  have hi' : Integrable (fun x => g (x + d)) volume :=
    (measurePreserving_add_right volume d).integrable_comp_of_integrable hi
  rw [integral_add hi hi', integral_add_right_eq_self, ← two_mul, norm_mul, Complex.norm_ofNat]

private lemma cut_integral_bound {g : Tor → ℂ} {U : Set Tor} (hm : MeasurableSet U)
    (hb : ∀ x, ‖g x‖ ≤ U.indicator (fun _ => (2:ℝ)) x) :
    ‖∫ x, g x‖ ≤ volume.real U * 2 := by
  have hmaj : Integrable (U.indicator (fun _ => (2:ℝ))) volume :=
    (integrable_const 2).indicator hm
  have h := norm_integral_le_of_norm_le hmaj (ae_of_all _ hb)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul] at h
  exact h

private lemma translate_cut {S : Set Tor} {E : Finset Tor} (hc : Cuts S E)
    {f : Tor → ℂ} (hi : Integrable f volume) (hf : ∀ y, ‖f y‖ = 1)
    {d : Tor} {r : ℝ} (hd : ‖d‖ ≤ r) (he : ∀ x, f (x+d) = -f x) :
    ‖∫ t in S, f t‖ ≤ E.card * (2*r) := by
  refine le_trans ?_ (volume_strips E ((norm_nonneg d).trans hd))
  rw [← integral_indicator hc.measurable]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp
  rw [translate_integral d (hi.indicator hc.measurable), mul_comm 2]
  exact cut_integral_bound (measurable_strips E r) (cut_size hc hf hd he)

lemma coeff_decay {S : Set Tor} {E : Finset Tor} (hc : Cuts S E) {h : ℕ} (hh : 0 < h) :
    ‖coeff S h‖ ≤ E.card / (h:ℝ) := by
  let r : ℝ := 1 / 2 / (h:ℝ)
  let d : Tor := ↑r
  have hd : ‖d‖ ≤ r := by
    have hh' := dist_coe_le r 0
    simpa only [d, AddCircle.coe_zero, dist_zero_right, sub_zero,
      abs_of_nonneg (show 0 ≤ r by unfold r; positivity)] using hh'
  have he (x : Tor) : wave h (x+d) = -wave h x := by
    have hz := fourier_add_half_inv_index (n := (h:ℤ)) (by omega) one_pos x
    simpa only [wave, d, r, Int.cast_natCast] using hz
  rw [show E.card / (h:ℝ) = (E.card:ℝ) * (2 * r) by unfold r; ring]
  exact translate_cut (f := fun t => conj (wave h t)) hc (tor_int (by fun_prop))
    (by intro t; simp) hd (by intro x; rw [he, map_neg])

def kernel (H : ℕ) (x : Tor) : ℝ := ‖dir H x‖^2 / H

@[fun_prop] lemma cont_kernel (H : ℕ) : Continuous (kernel H) := by
  unfold kernel
  fun_prop

lemma kernel_mass {H : ℕ} (hH : 0 < H) (t : Tor) :
    (∫ z : Tor, kernel H (t-z)) = 1 := by
  rw [integral_sub_left_eq_self]
  unfold kernel
  rw [integral_div, dir_integral, div_self (by positivity)]

def smooth (H : ℕ) (S : Set Tor) (t : Tor) : ℝ := ∫ z in S, kernel H (t-z)

lemma smooth_mem {H : ℕ} (hH : 0 < H) (S : Set Tor) (t : Tor) :
    smooth H S t ∈ Set.Icc (0:ℝ) 1 := by
  have hi := tor_int (show Continuous fun z : Tor => kernel H (t-z) by fun_prop)
  have hp (z : Tor) : 0 ≤ kernel H (t-z) := by unfold kernel; positivity
  exact ⟨integral_nonneg hp, (setIntegral_le_integral hi (ae_of_all _ hp)).trans (kernel_mass hH t).le⟩

lemma smooth_err {S : Set Tor} {E : Finset Tor} (hc : Cuts S E)
    {H : ℕ} (hH : 0 < H) {r : ℝ} (hr : 0 < r) {t : Tor} (ht : t ∉ strips E r) :
    |bit S t - smooth H S t| ≤ 1 / (r^2 * H) := by
  have hi := tor_int (show Continuous fun z : Tor => kernel H (t-z) by fun_prop)
  have hb (z : Tor) (hz : ¬ (t ∈ S ↔ z ∈ S)) : kernel H (t-z) ≤ 1 / (r^2 * H) := by
    obtain ⟨w,hw,hw'⟩ := hc.cross _ _ hz
    have hw'' : r < dist t w := lt_of_not_ge fun h =>
      ht (Set.mem_iUnion₂.mpr ⟨w,hw,Metric.mem_closedBall.mpr h⟩)
    have hd : ‖dir H (t-z)‖ * r ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((hw''.le.trans hw').trans_eq (dist_eq_norm t z))
        (norm_nonneg _)).trans (dir_tail _ _)
    rw [kernel, ← div_div, div_le_div_iff_of_pos_right (by positivity : 0 < (H:ℝ)),
      le_div_iff₀ (by positivity : 0 < r^2), ← mul_pow]
    exact pow_le_one₀ (by positivity) hd
  have hn (z : Tor) : ‖bit S t * kernel H (t-z) -
      S.indicator (fun w => kernel H (t-w)) z‖ ≤ 1 / (r^2 * H) := by
    have hp : 0 ≤ kernel H (t-z) := by unfold kernel; positivity
    by_cases h : t ∈ S <;> by_cases h' : z ∈ S
    · simp [bit, h, h']; positivity
    · simpa only [bit, Set.indicator_of_mem h, one_mul, Set.indicator_of_notMem h',
        sub_zero, Real.norm_eq_abs, abs_of_nonneg hp] using hb z (by simp [h, h'])
    · simp only [bit, Set.indicator_of_notMem h, zero_mul, Set.indicator_of_mem h',
        zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg hp]
      exact hb z (by simp [h, h'])
    · simp [bit, h, h']; positivity
  have h := (norm_integral_le_integral_norm (μ := volume) (fun z => bit S t * kernel H (t-z) -
    S.indicator (fun w => kernel H (t-w)) z)).trans
    (integral_mono ((hi.const_mul _).sub (hi.indicator hc.measurable)).norm (integrable_const _) hn)
  rw [integral_sub (hi.const_mul _) (hi.indicator hc.measurable), integral_const_mul,
    kernel_mass hH, mul_one, integral_indicator hc.measurable, integral_const, probReal_univ,
    one_smul, Real.norm_eq_abs] at h
  exact h

def weight (H h : ℕ) : ℝ := ((H:ℝ) - h) / H

lemma weight_mem {H h : ℕ} (hh : h ∈ Icc 1 H) : weight H h ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  have hH : 0 < H := h1.trans h2
  exact ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast h2)) (by positivity),
    (div_le_one (by positivity : 0 < (H:ℝ))).mpr (sub_le_self _ (by positivity))⟩

def amp (H : ℕ) (S : Set Tor) (h : ℕ) : ℂ := (weight H h : ℂ) * coeff S h

lemma kernel_expansion {H : ℕ} (hH : 0 < H) (x : Tor) :
    kernel H x = 1 + 2 * ∑ h ∈ Icc 1 H, weight H h * (wave h x).re := by
  rw [kernel, dir_sq, add_div, div_self (by positivity : (H:ℝ) ≠ 0), mul_div_assoc,
    sum_div]
  congr 2
  exact sum_congr rfl fun h _ => by unfold weight; ring

lemma smooth_expansion {H : ℕ} (hH : 0 < H) (S : Set Tor) (x : Tor) :
    smooth H S x - volume.real S =
      2 * (∑ h ∈ Icc 1 H, amp H S h * wave h x).re := by
  have hi (h : ℕ) (_ : h ∈ Icc 1 H) :
      Integrable (fun z : Tor => weight H h * (wave h (x-z)).re) (volume.restrict S) :=
    (tor_int (by fun_prop)).restrict
  unfold smooth
  simp_rw [kernel_expansion hH]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ hi).const_mul _),
    setIntegral_const, smul_eq_mul, mul_one, add_sub_cancel_left, integral_const_mul,
    integral_finsetSum _ hi, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  have hw : Integrable (fun z => wave h (x-z)) (volume.restrict S) := (tor_int (by fun_prop)).restrict
  rw [integral_const_mul, show (∫ z in S, (wave h (x-z)).re) =
    (∫ z in S, wave h (x-z)).re from integral_re hw]
  simp_rw [wave_sub]
  rw [integral_const_mul, amp, mul_assoc, Complex.mul_re (↑(weight H h)) _, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, coeff, mul_comm (wave h x)]

@[fun_prop] lemma smooth_cont {H : ℕ} (hH : 0 < H) (S : Set Tor) : Continuous (smooth H S) := by
  have he : smooth H S = fun x =>
      2 * (∑ h ∈ Icc 1 H, amp H S h * wave h x).re + volume.real S :=
    funext fun x => sub_eq_iff_eq_add.mp (smooth_expansion hH S x)
  rw [he]
  fun_prop

end ST
