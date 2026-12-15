import STVariance

/-! Testing block factors against a modulated integrable function. -/

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace ST

def factor (N : ℕ) (u : ℕ → ℝ) (S : ℕ → Set Tor) (w : ℕ → ℝ)
    (B : Finset ℕ) (y : ℝ) : ℝ := 1 + ∑ i ∈ B, w i * sm N u S i y

def probe (ν : Measure ℝ) (P : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ y, (P y : ℂ) * e (t*y) ∂ν

variable {ν : Measure ℝ} {A : ℝ → ℂ} {P : ℝ → ℝ}
    {u : ℕ → ℝ} {S : ℕ → Set Tor} {N : ℕ}

lemma probe_zero (ν : Measure ℝ) (P : ℝ → ℝ) : probe ν P 0 = ↑(∫ y, P y ∂ν) := by
  simp only [probe, zero_mul, show e 0 = 1 by simp [e], mul_one, integral_complex_ofReal]

lemma int_mod (hi : Integrable A ν) (t : ℝ) :
    Integrable (fun y => A y * e (t*y)) ν :=
  hi.mul_bdd (by fun_prop) (c := 1) (ae_of_all _ fun _ => (norm_e _).le)

lemma sm_cont (hn : 0 < N) (u : ℕ → ℝ) (S : ℕ → Set Tor) (i : ℕ) :
    Continuous (sm N u S i) :=
  (smooth_cont (by positivity : 0 < N^40) (S i)).comp (cont_point (u i))

lemma sm_mem (hn : 0 < N) (u : ℕ → ℝ) (S : ℕ → Set Tor) (i : ℕ) (y : ℝ) :
    sm N u S i y ∈ Set.Icc (0:ℝ) 1 := smooth_mem (by positivity) _ _

private lemma int_weight_mul (hn : 0 < N) (hi : Integrable A ν)
    (u : ℕ → ℝ) (S : ℕ → Set Tor) (i : ℕ) (r : ℝ) :
    Integrable (fun y => (A y * (r:ℂ)) * (sm N u S i y : ℂ)) ν := by
  refine (hi.mul_const (r:ℂ)).mul_bdd (c := 1)
    (Complex.continuous_ofReal.comp (sm_cont hn u S i)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (sm_mem hn u S i y).1]
  exact (sm_mem hn u S i y).2

private lemma test_series (hi : Integrable A ν) (s : Finset ℕ) (b : ℕ → ℂ) (v : ℕ → ℝ)
    (hz : ∀ h ∈ s, (∫ y, A y * e (v h * y) ∂ν) = 0) :
    (∫ y, A y * (∑ h ∈ s, b h * e (v h*y)) ∂ν) = 0 := by
  have he (y : ℝ) : A y * (∑ h ∈ s, b h * e (v h*y)) =
      ∑ h ∈ s, b h * (A y * e (v h*y)) := by
    rw [mul_sum]
    exact sum_congr rfl fun h _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ fun h _ => (int_mod hi (v h)).const_mul (b h)]
  exact sum_eq_zero fun h hh => by rw [integral_const_mul, hz h hh, mul_zero]

private lemma test_sm (hn : 0 < N) (hi : Integrable A ν) (u : ℕ → ℝ)
    (S : ℕ → Set Tor) (i : ℕ)
    (hz : ∀ h ∈ Icc 1 (N^40), ∀ v : ℝ, |v| = h * |u i| →
      (∫ y, A y * e (v*y) ∂ν) = 0) :
    (∫ y, A y * (sm N u S i y : ℂ) ∂ν) = (∫ y, A y ∂ν) * (volume.real (S i):ℂ) := by
  let s := Icc 1 (N^40)
  let b := amp (N^40) (S i)
  let v (h : ℕ) := (h:ℝ) * u i
  let F (y : ℝ) := ∑ h ∈ s, b h * e (v h*y)
  have he (y : ℝ) : (sm N u S i y : ℂ) = ↑(volume.real (S i)) + (F y + conj (F y)) := by
    rw [Complex.add_conj, ← Complex.ofReal_add, Complex.ofReal_inj, add_comm]
    apply sub_eq_iff_eq_add.mp
    rw [sm, smooth_expansion (by positivity)]
    simp only [F, v, s, b, point, wave_coe, mul_assoc]
  have hFi : Integrable (fun y => A y * F y) ν := by
    simp only [F, mul_sum, mul_left_comm (A _) (b _)]
    exact integrable_finsetSum _ fun h _ => (int_mod hi _).const_mul _
  have hFc : Integrable (fun y => A y * conj (F y)) ν := by
    simp only [F, map_sum, map_mul, ← e_neg, ← neg_mul, mul_sum, mul_left_comm (A _) (conj (b _))]
    exact integrable_finsetSum _ fun h _ => (int_mod hi _).const_mul _
  have hz' : (∫ y, A y * F y ∂ν) = 0 :=
    test_series hi _ _ _ fun h hh => hz h hh _ (by simp [v, abs_mul])
  have hz'' : (∫ y, A y * conj (F y) ∂ν) = 0 := by
    simp only [F, map_sum, map_mul, ← e_neg, ← neg_mul]
    exact test_series hi s (fun h => conj (b h)) (fun h => -v h)
      fun h hh => hz h hh _ (by simp [v, abs_mul])
  simp_rw [he, mul_add]
  have ha : Integrable (fun y => A y * F y + A y * conj (F y)) ν := hFi.add hFc
  rw [integral_add (hi.mul_const _) ha, integral_add hFi hFc, hz', hz'',
    zero_add, add_zero, integral_mul_const]

lemma probe_step (hn : 0 < N) (hi : Integrable P ν) (u : ℕ → ℝ) (S : ℕ → Set Tor)
    (w : ℕ → ℝ) (B : Finset ℕ) (t : ℝ)
    (hz : ∀ i ∈ B, ∀ v : ℝ, |u i| ≤ |v| → |v| ≤ (N:ℝ)^40 * |u i| →
      probe ν P (t+v) = 0) :
    probe ν (fun y => P y * factor N u S w B y) t =
      probe ν P t * ↑(1 + ∑ i ∈ B, w i * volume.real (S i) : ℝ) := by
  let A (y : ℝ) := (P y:ℂ) * e (t*y)
  have hA : Integrable A ν := int_mod hi.ofReal t
  let G (i : ℕ) (y : ℝ) := A y * (w i:ℂ) * (sm N u S i y:ℂ)
  have hG (i : ℕ) (_ : i ∈ B) : Integrable (G i) ν := int_weight_mul hn hA u S i (w i)
  have he (y : ℝ) : ((P y * factor N u S w B y : ℝ):ℂ) * e (t*y) = A y + ∑ i ∈ B, G i y := by
    simp only [factor, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum,
      mul_add, mul_one, add_mul, mul_sum, sum_mul]
    exact congrArg (A y + ·) (sum_congr rfl fun i _ => by unfold G A; ring)
  have hm (i : ℕ) (hiB : i ∈ B) : (∫ y, G i y ∂ν) =
      (∫ y, A y ∂ν) * (↑(w i) * ↑(volume.real (S i))) := by
    unfold G
    rw [test_sm hn (hA.mul_const (w i:ℂ)) u S i, integral_mul_const, mul_assoc]
    intro h hh v hv
    have hz' := hz i hiB v (by
      rw [hv]
      exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (mem_Icc.mp hh).1))
      (by rw [hv]; gcongr; exact_mod_cast (mem_Icc.mp hh).2)
    have heq (y : ℝ) : A y * (w i : ℂ) * e (v*y) =
        (P y:ℂ) * e ((t+v)*y) * (w i:ℂ) := by
      rw [add_mul, e_add]
      unfold A
      ring
    simp_rw [heq]
    rw [integral_mul_const]
    exact (congrArg (· * (w i:ℂ)) hz').trans (zero_mul _)
  unfold probe
  simp_rw [he]
  rw [integral_add hA (integrable_finsetSum _ hG), integral_finsetSum _ hG, sum_congr rfl hm]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_mul,
    mul_add, mul_one, mul_sum, A]

lemma int_factor_mul (hn : 0 < N) (hi : Integrable P ν) (u : ℕ → ℝ) (S : ℕ → Set Tor)
    (w : ℕ → ℝ) (B : Finset ℕ) :
    Integrable (fun y => P y * factor N u S w B y) ν := by
  simp only [factor, mul_add, mul_one, mul_sum, ← mul_assoc]
  refine hi.add (integrable_finsetSum _ fun i _ => (hi.mul_const _).mul_bdd
    (sm_cont hn u S i).aestronglyMeasurable (c := 1) (ae_of_all _ fun y => ?_))
  rw [Real.norm_of_nonneg (sm_mem hn u S i y).1]
  exact (sm_mem hn u S i y).2

end ST
