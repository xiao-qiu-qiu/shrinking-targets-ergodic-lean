import STTargets
import STGapGrowth
import Mathlib.MeasureTheory.Integral.Prod

/-! Period averaging with an arbitrary bounded, slowly varying weight.
The cost of the variation carries the full factor `volume.real S`. -/

open MeasureTheory Set
noncomputable section
namespace ST.Lag

def P := volume.restrict (Ioc (0 : ℝ) 1)

instance prob : IsProbabilityMeasure P := ⟨by simp [P]⟩

lemma P_eq : P = volume.restrict (Icc (0 : ℝ) 1) := Measure.restrict_congr_set Ioc_ae_eq_Icc

def hit (S : Set Tor) (u y : ℝ) : ℝ := S.indicator (fun _ => 1) (↑(u*y) : Tor)

variable {S : Set Tor} {E : Finset Tor} {u v M : ℝ} {H G : ℝ → ℝ}

lemma hit_cases (S : Set Tor) (u y : ℝ) : hit S u y = 0 ∨ hit S u y = 1 := by
  by_cases h : (↑(u*y) : Tor) ∈ S <;> simp [hit, h]

lemma hit_nn (S : Set Tor) (u y : ℝ) : 0 ≤ hit S u y := by
  rcases hit_cases S u y with h | h <;> simp [h]

lemma hit_abs (S : Set Tor) (u y : ℝ) : |hit S u y| ≤ 1 := by
  rcases hit_cases S u y with h | h <;> simp [h]

lemma hit_meas (hm : MeasurableSet S) (u : ℝ) : Measurable (hit S u) := by
  have h : Measurable (fun y : ℝ => (↑(u*y) : Tor)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp (measurable_const.mul measurable_id)
  exact (measurable_const.indicator hm).comp h

lemma bounded_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact h x)

lemma hit_int (hm : MeasurableSet S) (u : ℝ) : Integrable (hit S u) P :=
  bounded_int (hit_meas hm u) (hit_abs S u)

lemma period_avg (hm : MeasurableSet S) (hu : 0 < u) (y : ℝ) :
    ∫ t, hit S u (y + t/u) ∂P = volume.real S := by
  let A := S.indicator (fun _ => (1 : ℝ))
  let φ (t : ℝ) : Tor := (↑t : Tor) + ↑(u*y)
  have hp : MeasurePreserving (fun t : ℝ => (↑t : Tor)) P volume := by
    simpa only [P, zero_add] using AddCircle.measurePreserving_mk 1 0
  have hφ : MeasurePreserving φ P volume := (measurePreserving_add_right volume _).comp hp
  have hA : Measurable A := measurable_const.indicator hm
  have he (t : ℝ) : hit S u (y + t/u) = A (φ t) := by
    unfold hit φ A
    rw [mul_add, mul_div_cancel₀ _ hu.ne', add_comm, AddCircle.coe_add]
  simp_rw [he]
  rw [← integral_map hφ.aemeasurable hA.aestronglyMeasurable, hφ.map_eq,
    integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]

private lemma shift_cost (hm : Measurable H) (hb : ∀ y, |H y| ≤ M) {d : ℝ} (hd : 0 ≤ d) :
    (∫ y, H y ∂P) - 2*M*d ≤ ∫ y, H (y+d) ∂P := by
  have hi (a b : ℝ) (h : a ≤ b) : IntervalIntegrable H volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (bounded_int hm hb)
  have hb' (a b : ℝ) : |∫ y in a..b, H y| ≤ M * |b-a| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => by
      rw [Real.norm_eq_abs]
      exact hb y
  unfold P
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right, zero_add]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 1 zero_le_one)
    (hi 1 (1+d) (by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 d hd) (hi d (1+d) (by linarith))
  have h3 := hb' 0 d
  have h4 := hb' 1 (1+d)
  rw [sub_zero, abs_of_nonneg hd] at h3
  rw [add_sub_cancel_left, abs_of_nonneg hd] at h4
  linarith only [h1, h2, (abs_le.mp h3).2, (abs_le.mp h4).1]

lemma average_bound (hs : MeasurableSet S) (hu : 0 < u) (hm : Measurable H)
    (hb : ∀ y, |H y| ≤ M) (hg : Integrable G P)
    (hvar : ∀ y t : ℝ, t ∈ Ioc (0 : ℝ) 1 → H (y+t/u) ≤ H y + G y) :
    (∫ y, H y * hit S u y ∂P) ≤ ((∫ y, H y ∂P) + ∫ y, G y ∂P) * volume.real S + 2*M/u := by
  let f (y : ℝ) := H y * hit S u y
  let F (y t : ℝ) := f (y+t/u)
  have hf : Measurable f := hm.mul (hit_meas hs u)
  have hfb (y : ℝ) : |f y| ≤ M := by
    unfold f
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hit_abs _ _ _)).trans (hb y)
  have hi : Integrable (Function.uncurry F) (P.prod P) := by
    have hmeas : Measurable (Function.uncurry F) :=
      hf.comp (measurable_fst.add (measurable_snd.div_const _))
    exact bounded_int hmeas (fun _ => hfb _)
  have hM := (abs_nonneg _).trans (hb 0)
  have ht : ∀ᵐ t ∂P, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  rw [← sub_le_iff_le_add]
  calc
    _ = ∫ _t, (∫ y, f y ∂P) - 2*M/u ∂P := by simp [f]
    _ ≤ ∫ t, ∫ y, F y t ∂P ∂P := by
      refine integral_mono_ae (integrable_const _) hi.integral_prod_right ?_
      filter_upwards [ht] with t ht'
      refine le_trans ?_ (shift_cost hf hfb (div_nonneg ht'.1.le hu.le))
      refine sub_le_sub_left ?_ _
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht'.2) hu.le
    _ = ∫ y, ∫ t, F y t ∂P ∂P := (integral_integral_swap hi).symm
    _ ≤ ∫ y, (H y + G y) * volume.real S ∂P := by
      refine integral_mono hi.integral_prod_left (((bounded_int hm hb).add hg).mul_const _) ?_
      intro y
      have h1 : Integrable (F y) P := bounded_int (hf.comp (by fun_prop :
        Measurable (fun t : ℝ => y+t/u))) (fun _ => hfb _)
      have h2 : Integrable (fun t => hit S u (y+t/u)) P :=
        bounded_int ((hit_meas hs u).comp (by fun_prop : Measurable (fun t : ℝ => y+t/u)))
          (fun _ => hit_abs _ _ _)
      change (∫ t, F y t ∂P) ≤ (H y + G y) * volume.real S
      rw [← period_avg hs hu y, ← integral_const_mul]
      refine integral_mono_ae h1 (h2.const_mul _) ?_
      filter_upwards [ht] with t ht'
      exact mul_le_mul_of_nonneg_right (hvar y t ht') (hit_nn _ _ _)
    _ = _ := by rw [integral_mul_const, integral_add (bounded_int hm hb) hg]

lemma hit_mean_le (hm : MeasurableSet S) (hu : 0 < u) :
    (∫ y, hit S u y ∂P) ≤ volume.real S + 2/u := by
  simpa using average_bound hm hu (H := fun _ => 1) (M := 1) measurable_const
    (fun _ => by norm_num) (G := fun _ => 0) (integrable_const _) (fun _ _ _ => by simp)

lemma hit_stable (hc : Cuts S E) (hu : 0 < u) {y d r : ℝ} (hd : 0 ≤ d) (hr : u*d ≤ r)
    (hout : (↑(u*y) : Tor) ∉ strips E r) : hit S u (y+d) = hit S u y := by
  have he : (↑(u*y) : Tor) ∈ S ↔ (↑(u*(y+d)) : Tor) ∈ S := by
    by_contra he
    obtain ⟨z,hz,hz'⟩ := hc.cross _ _ he
    apply hout
    refine mem_iUnion₂.mpr ⟨z,hz,Metric.mem_closedBall.mpr (hz'.trans ?_)⟩
    refine (dist_coe_le _ _).trans ?_
    rw [mul_add, sub_add_cancel_left, abs_neg, abs_of_nonneg (mul_nonneg hu.le hd)]
    exact hr
  by_cases h : (↑(u*y) : Tor) ∈ S
  · simp [hit, h, he.mp h]
  · simp [hit, h, mt he.mpr h]

end ST.Lag
