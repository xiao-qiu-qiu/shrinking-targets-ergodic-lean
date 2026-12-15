import STTargets
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! A one-sided expansion of the Fejér kernel. Only positive frequencies
enter the near-resonance sum. -/

noncomputable section
open MeasureTheory Finset
open scoped Real ComplexConjugate

namespace ST

def e (t : ℝ) : ℂ := Real.fourierChar t

@[simp] lemma norm_e (t : ℝ) : ‖e t‖ = 1 := Circle.norm_coe _

@[fun_prop] lemma cont_e : Continuous e := by unfold e; fun_prop

lemma e_exp (t : ℝ) : e t = Complex.exp (Complex.I * ↑(2 * π * t : ℝ)) := by
  rw [e, Real.fourierChar_apply, mul_comm]

lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, AddChar.map_add_eq_mul, Circle.coe_mul]

lemma e_neg (t : ℝ) : e (-t) = conj (e t) := by
  rw [e_exp, e_exp, ← Complex.exp_conj]
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, mul_neg, neg_mul]

lemma e_sub (s t : ℝ) : e (s - t) = e s * conj (e t) := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma chord_upper (x : ℝ) : ‖e x - 1‖ ≤ 8 * |x| := by
  rw [e_exp]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

lemma e_lipschitz (s t : ℝ) : ‖e s - e t‖ ≤ 8 * |s - t| := by
  have h : e s - e t = (e (s-t) - 1) * e t := by
    rw [sub_mul, ← e_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_e, mul_one]
  exact chord_upper _

def wave (h : ℕ) (t : Tor) : ℂ := fourier (h : ℤ) t

@[fun_prop] lemma wave_cont (h : ℕ) : Continuous (wave h) := (fourier (h : ℤ)).continuous

@[simp] lemma norm_wave (h : ℕ) (t : Tor) : ‖wave h t‖ = 1 := Circle.norm_coe _

lemma wave_coe (h : ℕ) (x : ℝ) : wave h (x : Tor) = e (h * x) := by
  rw [wave, fourier_coe_apply, e_exp]
  push_cast
  congr 1
  ring

lemma wave_sub (h : ℕ) (t u : Tor) : wave h (t-u) = wave h t * conj (wave h u) := by
  rw [← coe_repr01 t, ← coe_repr01 u, ← AddCircle.coe_sub, wave_coe, wave_coe, wave_coe,
    mul_sub, e_sub]

lemma tor_int {V : Type*} [NormedAddCommGroup V] {f : Tor → V} (hf : Continuous f) :
    Integrable f volume := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma wave_int {h : ℕ} (hh : 0 < h) : (∫ x : Tor, wave h x) = 0 := by
  have hz : (h : ℤ) ≠ 0 := by omega
  have h1 := integral_add_right_eq_self (μ := volume) (wave h) (↑((1:ℝ) / 2 / (h:ℤ)) : Tor)
  simp only [wave, fourier_add_half_inv_index hz one_pos, integral_neg] at h1
  exact neg_eq_self.mp h1

def dir (H : ℕ) (x : Tor) : ℂ := ∑ j ∈ range H, wave j x

@[fun_prop] lemma cont_dir (H : ℕ) : Continuous (dir H) := by
  unfold dir
  fun_prop

private lemma dir_cross (H : ℕ) (x : Tor) :
    wave H x * conj (dir H x) = ∑ h ∈ Icc 1 H, wave h x := by
  rw [dir, map_sum, mul_sum]
  refine sum_bij' (fun j _ => H-j) (fun h _ => H-h) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range, mem_Icc]; omega
  · simp only [mem_range, mem_Icc]; omega
  · simp only [mem_range]; omega
  · simp only [mem_Icc]; omega
  · intro j hj
    rw [wave, wave, ← fourier_neg, ← fourier_add, wave, Nat.cast_sub (mem_range.mp hj).le,
      sub_eq_add_neg]

lemma dir_sq (H : ℕ) (x : Tor) :
    ‖dir H x‖ ^ 2 = H + 2 * ∑ h ∈ Icc 1 H, ((H:ℝ) - h) * (wave h x).re := by
  induction H with
  | zero => simp [dir]
  | succ H ih =>
    have hd : dir (H+1) x = wave H x + dir H x := by rw [dir, sum_range_succ, add_comm, dir]
    rw [hd, Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm,
      norm_wave, dir_cross, Complex.re_sum, ih, sum_Icc_succ_top (by omega : 1 ≤ H+1)]
    push_cast
    simp only [add_sub_right_comm (H:ℝ) 1, add_mul, one_mul, sum_add_distrib]
    ring

lemma dir_integral (H : ℕ) : (∫ x : Tor, ‖dir H x‖ ^ 2) = H := by
  have hi (h : ℕ) (_ : h ∈ Icc 1 H) :
      Integrable (fun x : Tor => ((H:ℝ) - h) * (wave h x).re) volume := tor_int (by fun_prop)
  simp_rw [dir_sq]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ hi).const_mul _),
    integral_const_mul, integral_finsetSum _ hi, integral_const, probReal_univ, one_smul]
  have hz (h : ℕ) (hh : h ∈ Icc 1 H) : (∫ x : Tor, (wave h x).re) = 0 := by
    exact (integral_re (tor_int (wave_cont h))).trans (by rw [wave_int (mem_Icc.mp hh).1]; rfl)
  rw [sum_eq_zero fun h hh => by rw [integral_const_mul, hz h hh, mul_zero]]
  ring

lemma dir_tail (H : ℕ) (x : Tor) : ‖dir H x‖ * ‖x‖ ≤ 1 := by
  obtain ⟨t, ht, ht'⟩ := lift_norm x
  have hhalf : |t| ≤ 1/2 := by
    rw [ht']
    simpa only [abs_one] using AddCircle.norm_le_half_period (x := x) 1 one_ne_zero
  have hs := Real.mul_abs_le_abs_sin (x := π*t) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  have hc : 2 * ‖x‖ ≤ ‖e t - 1‖ := by
    rw [e_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      show 2*π*t/2 = π*t by ring, abs_of_pos (by norm_num : (0:ℝ)<2), ← ht']
    linarith [abs_nonneg (Real.sin (π*t))]
  have hw (j : ℕ) : wave j x = e t ^ j := by
    rw [← ht, wave_coe]
    induction j with
    | zero => simp [e]
    | succ j ih => rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]
  have he : dir H x = ∑ j ∈ range H, e t ^ j := by simp_rw [dir, hw]
  have h := mul_le_mul_of_nonneg_left hc (norm_nonneg (dir H x))
  rw [← norm_mul, he, geom_sum_mul] at h
  have hb := norm_sub_le (e t ^ H) 1
  rw [norm_pow, norm_e, one_pow, norm_one] at hb
  rw [he]
  linarith

lemma dir_near (H : ℕ) {t : Tor} (ht : 16 * (H:ℝ) * ‖t‖ ≤ 1) :
    (H:ℝ) ^ 2 ≤ 4 * ‖dir H t‖ ^ 2 := by
  obtain ⟨u,hu,hu'⟩ := lift_norm t
  have he : ‖dir H t - (H:ℂ)‖ ≤ H * (1 / 2 : ℝ) := by
    have hc : (H:ℂ) = ∑ _ ∈ range H, (1:ℂ) := by simp
    rw [dir, hc, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hB : ∀ j ∈ range H, ‖wave j t - 1‖ ≤ 1/2 := by
      intro j hj
      rw [← hu, wave_coe]
      refine (chord_upper _).trans ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j), hu']
      have hle : (j:ℝ) ≤ H := by exact_mod_cast (mem_range.mp hj).le
      nlinarith [mul_le_mul_of_nonneg_right hle (norm_nonneg t)]
    simpa using sum_le_sum hB
  have hl := norm_sub_le (dir H t) (dir H t - (H:ℂ))
  rw [sub_sub_cancel, Complex.norm_natCast] at hl
  nlinarith [norm_nonneg (dir H t), Nat.cast_nonneg (α := ℝ) H]

end ST
