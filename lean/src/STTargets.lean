import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-! Passage from arbitrary finite unions of intervals to cuts on the circle. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace ST

abbrev Tor := AddCircle (1 : ℝ)

instance torProbability : IsProbabilityMeasure (volume : Measure Tor) :=
  ⟨UnitAddCircle.measure_univ⟩

def repr01 (x : Tor) : ℝ := (AddCircle.measurableEquivIco 1 0 x).val

lemma repr01_mem (x : Tor) : repr01 x ∈ Ico (0 : ℝ) 1 := by
  simpa only [repr01, zero_add] using (AddCircle.measurableEquivIco 1 0 x).property

@[simp] lemma coe_repr01 (x : Tor) : (repr01 x : Tor) = x := AddCircle.coe_equivIco

@[simp] lemma repr01_coe (x : ℝ) : repr01 (x : Tor) = Int.fract x := by
  have h (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : t ∈ Ico (0 : ℝ) (0+1) := by simpa
  rw [← AddCircle.coe_eq_coe_iff_of_mem_Ico (h _ (repr01_mem (x : Tor)))
    (h _ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)]
  simp

@[fun_prop] lemma measurable_repr01 : Measurable repr01 :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

lemma volume_repr01 {I : Set ℝ} (hm : MeasurableSet I) (hs : I ⊆ Ico 0 1) :
    volume.real (repr01 ⁻¹' I) = volume.real I := by
  have h := (AddCircle.measurePreserving_mk 1 0).measure_preimage
    (hm.preimage measurable_repr01).nullMeasurableSet
  have hme := (hm.preimage measurable_repr01).preimage (AddCircle.measurePreserving_mk 1 0).measurable
  rw [zero_add, ← restrict_Ico_eq_restrict_Ioc, Measure.restrict_apply hme] at h
  have e : ((↑) : ℝ → Tor) ⁻¹' (repr01 ⁻¹' I) ∩ Ico 0 1 = I := by
    ext x
    simp only [mem_inter_iff, mem_preimage, repr01_coe]
    exact ⟨fun ⟨hi, hx⟩ => (Int.fract_eq_self.mpr hx) ▸ hi,
      fun hi => ⟨by rwa [Int.fract_eq_self.mpr (hs hi)], hs hi⟩⟩
  exact congrArg ENNReal.toReal (h.symm.trans (congrArg volume e))

lemma dist_coe_le (x y : ℝ) : dist (x : Tor) (y : Tor) ≤ |x-y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

lemma lift_norm (t : Tor) : ∃ x : ℝ, (x : Tor) = t ∧ |x| = ‖t‖ := by
  let u := repr01 t
  have hu : (u : Tor) = t := coe_repr01 t
  have hz : ((round u : ℝ) : Tor) = 0 := by
    simpa only [zsmul_eq_mul, mul_one] using
      (AddCircle.coe_zsmul (1 : ℝ) (n := round u) (x := (1 : ℝ))).trans
        (by rw [AddCircle.coe_period, smul_zero])
  exact ⟨u - round u, by rw [AddCircle.coe_sub, hz, sub_zero, hu],
    (UnitAddCircle.norm_eq (x := u)).symm.trans (congrArg norm hu)⟩

/-- All membership changes are witnessed by a nearby endpoint, including
changes at the endpoints themselves. -/
structure Cuts (S : Set Tor) (E : Finset Tor) : Prop where
  measurable : MeasurableSet S
  cross : ∀ x y : Tor, ¬ (x ∈ S ↔ y ∈ S) → ∃ z ∈ E, dist x z ≤ dist x y

private lemma interval_cross {J : Set ℝ} (hc : J.OrdConnected) (hb : J ⊆ Ico 0 1)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∉ J) :
    ∃ z ∈ ({sInf J, sSup J} : Finset ℝ), |x-z| ≤ |x-y| ∧ |y-z| ≤ |x-y| := by
  rcases le_total x y with h | h
  · have hs := le_csSup (show BddAbove J from ⟨1, fun _ ht => (hb ht).2.le⟩) hx
    have he : sSup J ≤ y := csSup_le ⟨x, hx⟩ fun _ ht =>
      le_of_not_gt fun hh => hy (hc.out hx ht ⟨h, hh.le⟩)
    refine ⟨sSup J, by simp, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr he)]
    constructor <;> linarith
  · have hs := csInf_le (show BddBelow J from ⟨0, fun _ ht => (hb ht).1⟩) hx
    have he : y ≤ sInf J := le_csInf ⟨x, hx⟩ fun _ ht =>
      le_of_not_gt fun hh => hy (hc.out ht hx ⟨hh.le, h⟩)
    refine ⟨sInf J, by simp, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr he)]
    constructor <;> linarith

theorem cuts_of_intervals (I : Set ℝ) (F : Finset (Set ℝ))
    (hF : ∀ J ∈ F, OrdConnected J) (hI : I = ⋃ J ∈ F, J) (hs : I ⊆ Ico 0 1) :
    MeasurableSet I ∧ ∃ E : Finset Tor, E.card ≤ 2 * F.card + 1 ∧ Cuts (repr01 ⁻¹' I) E := by
  have hm : MeasurableSet I := hI.symm ▸
    F.measurableSet_biUnion (fun J hJ => (hF J hJ).measurableSet)
  let ends (J : Set ℝ) : Finset Tor := {↑(sInf J), ↑(sSup J)}
  let E := insert (0 : Tor) (F.biUnion ends)
  refine ⟨hm, E, ?_, hm.preimage measurable_repr01, ?_⟩
  · calc
      _ ≤ (F.biUnion ends).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ _J ∈ F, 2) + 1 := Nat.add_le_add_right
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun J _ =>
          (Finset.card_insert_le _ _).trans (by simp))) _
      _ = _ := by simp [mul_comm]
  intro x y hxy
  obtain ⟨t, ht, hat⟩ := lift_norm (y-x)
  rw [← dist_eq_norm, dist_comm] at hat
  let u := repr01 x
  let v := u + t
  have hu : (u : Tor) = x := coe_repr01 x
  have hv : (v : Tor) = y := by
    rw [show v = u + t from rfl, AddCircle.coe_add, ht, hu, add_sub_cancel]
  have hd : |u - v| = dist x y := by simp [v, hat]
  by_cases hv' : v ∈ Ico (0 : ℝ) 1
  · have hy : repr01 y = v := by rw [← hv, repr01_coe, Int.fract_eq_self.mpr hv']
    change ¬ (u ∈ I ↔ repr01 y ∈ I) at hxy
    rw [hy] at hxy
    have hj (J : Set ℝ) (hJ : J ∈ F) : J ⊆ I := by
      rw [hI]
      exact fun _ ht => mem_iUnion₂.mpr ⟨J, hJ, ht⟩
    have aux (J : Set ℝ) (hJ : J ∈ F) (z : ℝ) (hz : z ∈ ({sInf J, sSup J} : Finset ℝ))
        (h : |u-z| ≤ |u-v|) : ∃ w ∈ E, dist x w ≤ dist x y := by
      refine ⟨(z : Tor), Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨J,hJ,?_⟩), ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [ends]
      · exact (hu ▸ dist_coe_le u z : dist x (z : Tor) ≤ |u-z|).trans (h.trans hd.le)
    by_cases hi : u ∈ I
    · have ho : v ∉ I := fun hvI => hxy (iff_of_true hi hvI)
      rw [hI, mem_iUnion₂] at hi
      obtain ⟨J,hJ,h⟩ := hi
      obtain ⟨z,hz,hz',-⟩ := interval_cross (hF J hJ) ((hj J hJ).trans hs) h
        (fun hvJ => ho (hj J hJ hvJ))
      exact aux J hJ z hz hz'
    · have hin : v ∈ I := by by_contra h; exact hxy (iff_of_false hi h)
      rw [hI, mem_iUnion₂] at hin
      obtain ⟨J,hJ,h⟩ := hin
      obtain ⟨z,hz,-,hz'⟩ := interval_cross (hF J hJ) ((hj J hJ).trans hs) h
        (fun huJ => hi (hj J hJ huJ))
      rw [abs_sub_comm v u] at hz'
      exact aux J hJ z hz hz'
  · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
    have hu0 : u ∈ Ico (0 : ℝ) 1 := repr01_mem x
    rw [← hd, ← hu]
    rcases not_and_or.mp hv' with h | h
    · have hh := dist_coe_le u 0
      rw [AddCircle.coe_zero, sub_zero, abs_of_nonneg hu0.1] at hh
      exact hh.trans (le_trans (by linarith : u ≤ u - v) (le_abs_self _))
    · have hh := dist_coe_le u 1
      rw [AddCircle.coe_period, abs_of_nonpos (sub_nonpos.mpr hu0.2.le)] at hh
      exact hh.trans (le_trans (by linarith : -(u-1) ≤ -(u-v)) (neg_le_abs _))

def strips (E : Finset Tor) (r : ℝ) : Set Tor := ⋃ z ∈ E, closedBall z r

lemma measurable_strips (E : Finset Tor) (r : ℝ) : MeasurableSet (strips E r) :=
  E.measurableSet_biUnion fun _ _ => measurableSet_closedBall

lemma volume_strips (E : Finset Tor) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (strips E r) ≤ E.card * (2*r) := by
  refine (measureReal_biUnion_finset_le E (fun z => closedBall z r)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [measureReal_def, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact min_le_right _ _

end ST
