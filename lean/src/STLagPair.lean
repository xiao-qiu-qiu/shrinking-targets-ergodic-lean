import STLagPast

/-! A one-step estimate for a signed pair. Averaging first at the fast
frequency gives the full target measure on the error term. Only the short
lags require a second average at the slow frequency. -/

open MeasureTheory Finset
noncomputable section
namespace ST.Lag

variable {D : Data} {N i j h : ℕ} {F : ℝ → ℝ} {s : ℝ}

lemma signed_abs {x : ℝ} (hs : |s| ≤ 1) (hx : |x| ≤ 1) : |s*x| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans hs

lemma end_cost (hd : Ready D N) (hi : i ∈ shell N) :
    2 * cap N / D.u i ≤ 2 * cap N * tiny N := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hd.large i hi) (mul_nonneg (by norm_num) (cap_nn _))

lemma Past.edge_mass (hp : Past D N (i+h) F) (hd : Ready D N)
    (hi : i ∈ shell N) (hj : i+h ∈ shell N) :
    (∫ y, F y * edge D i (D.u i / D.u (i+h)) y ∂P) ≤
      2*D.L * rate D h * (∫ y, F y ∂P) + overhead D N + 2 * cap N * tiny N + cap N * cost D N := by
  have hi1 := hd.hN.trans (mem_Ico.mp hi).1
  have hj1 := hd.hN.trans (mem_Ico.mp hj).1
  have hr := div_pos (D.hu i hi1) (D.hu (i+h) hj1)
  have hc := cap_nn N
  have ht := tiny_nn N
  have ho := overhead_nn D N
  have hm := cost_nn D N
  have hf := integral_nonneg (μ := P) hp.nn
  have hpos := rate_pos D h
  rcases le_total (gap D N) h with hlong | hshort
  · have he := ST.Lag.edge_mass hd hi hr.le (hd.sep i hi _ hj (by omega))
    calc
      _ ≤ ∫ y, cap N * edge D i (D.u i / D.u (i+h)) y ∂P := by
        refine integral_mono (hp.edge_int _ _) ((ST.Lag.edge_int D i _).const_mul _) fun y => ?_
        exact mul_le_mul_of_nonneg_right (hp.bound y) (edge_nn _ _ _ _)
      _ ≤ cap N * cost D N := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left he hc
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · let A := strips (D.E i) (D.u i / D.u (i+h))
    have hA : volume.real A ≤ 2*D.L * rate D h := by
      have hcard : ((D.E i).card : ℝ) ≤ D.L := by exact_mod_cast (D.hc i hi1).1
      refine (volume_strips _ hr.le).trans ?_
      rw [mul_left_comm, ← mul_assoc]
      have := ratio_le D hi1 h
      gcongr
    have av := average_bound (measurable_strips (D.E i) (D.u i / D.u (i+h))) (D.hu i hi1) hp.meas hp.abs_le
      (osc_int D N (i+h)) (fun y t ht' => sub_le_iff_le_add'.mp
        ((le_abs_self _).trans (hp.vary hd hi y t ht' (by omega))))
    refine av.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hA hf
    have hA' : volume.real A ≤ 1 :=
      (measureReal_mono (μ := volume) (Set.subset_univ A)).trans (by simp)
    have h2 := (mul_le_of_le_one_right (integral_nonneg (μ := P) (osc_nn D N (i+h)))
      hA').trans (osc_mass hd (i+h))
    unfold A at h1 h2
    linarith only [h1, h2, end_cost hd hi, mul_nonneg hc hm]

private lemma W_change (hi : 1 ≤ i) (hj : 1 ≤ j) (y t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    |W D i (y + t/D.u j) - W D i y| ≤ edge D i (D.u i / D.u j) y := by
  have hu := D.hu i hi
  have hv := D.hu j hj
  have hratio : D.u i * (t/D.u j) ≤ D.u i / D.u j := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hu.le ht.2) hv.le
  by_cases e : (↑(D.u i * y) : Tor) ∈ strips (D.E i) (D.u i / D.u j)
  · have he : edge D i (D.u i / D.u j) y = 1 := Set.indicator_of_mem e (fun _ => (1 : ℝ))
    rw [he, W, W, sub_sub_sub_cancel_right]
    have h1 : X D i y ≤ 1 := (le_abs_self _).trans (hit_abs _ _ _)
    have h2 : X D i (y+t/D.u j) ≤ 1 := (le_abs_self _).trans (hit_abs _ _ _)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (X_nn _ _ _)).trans h2,
      (sub_le_self _ (X_nn _ _ _)).trans h1⟩
  · have he := hit_stable (D.hc i hi).2 hu (div_nonneg ht.1.le hv.le) hratio e
    rw [W, W, X, he, sub_self, abs_zero]
    exact edge_nn _ _ _ _

private lemma Past.product_vary (hp : Past D N j F) (hd : Ready D N) (hi : i ∈ shell N)
    (hj : j ∈ shell N) (hs : |s| ≤ 1) (y t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    F (y+t/D.u j) * (s * W D i (y+t/D.u j)) ≤ F y * (s * W D i y) +
      (osc D N j y + F y * edge D i (D.u i / D.u j) y) := by
  have hi1 := hd.hN.trans (mem_Ico.mp hi).1
  have hj1 := hd.hN.trans (mem_Ico.mp hj).1
  let z := y+t/D.u j
  have h1 : (F z - F y) * (s * W D i z) ≤ osc D N j y := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (signed_abs hs (W_abs D hi1 z))).trans
      (hp.vary hd hj y t ht (by omega))
  have h2 : F y * (s * (W D i z - W D i y)) ≤ F y * edge D i (D.u i / D.u j) y := by
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (hp.nn _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (W_change hi1 hj1 y t ht)
  dsimp only [z] at h1 h2
  linarith only [h1, h2]

/-- The conditional drift of a signed pair has a geometric profile, with
an additive error of at most `1/N` even for the capped exponential weights. -/
lemma Past.pair_bound (hp : Past D N (i+h) F) (hd : Ready D N) (hi : i ∈ window N h)
    (hs : |s| ≤ 1) :
    (∫ y, F y * (s * pair D h i y) ∂P) ≤ bias D N h * (∫ y, F y ∂P) + 1/(N : ℝ) := by
  obtain ⟨hi', hj⟩ := window_mem hi
  have hi1 := hd.hN.trans (mem_Ico.mp hi').1
  have hj1 := hd.hN.trans (mem_Ico.mp hj).1
  let H (y : ℝ) := F y * (s * W D i y)
  let r := D.u i / D.u (i+h)
  let G (y : ℝ) := osc D N (i+h) y + F y * edge D i r y
  have hm : Measurable H := hp.meas.mul (measurable_const.mul (W_meas D hi1))
  have hb (y : ℝ) : |H y| ≤ cap N := by
    unfold H
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (signed_abs hs (W_abs D hi1 _))).trans (hp.abs_le y)
  have hG : Integrable G P := (osc_int _ _ _).add (hp.edge_int i r)
  have av := average_bound (D.hc _ hj1).2.measurable (D.hu _ hj1) hm hb hG
    (hp.product_vary hd hi' hj hs)
  rw [D.hm _ hj1] at av
  have h1 : Integrable (fun y => H y * X D (i+h) y) P :=
    (bounded_int hm hb).mul_bdd (X_meas D hj1).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hit_abs _ _ _)
  have h2 := (bounded_int (μ := P) hm hb).mul_const (p D (i+h))
  have e (y : ℝ) : F y * (s * pair D h i y) = H y * X D (i+h) y - H y * p D (i+h) := by
    unfold H pair W
    ring
  simp_rw [e]
  rw [integral_sub h1 h2, integral_mul_const]
  have hG' : (∫ y, G y ∂P) ≤ 2*D.L * rate D h * (∫ y, F y ∂P) +
      (2*overhead D N + cap N*cost D N + 2*cap N*tiny N) := by
    unfold G
    rw [integral_add (osc_int _ _ _) (hp.edge_int _ _)]
    unfold r
    linarith only [hp.edge_mass hd hi' hj, osc_mass hd (i+h)]
  have hmain : (∫ y, G y ∂P) * p D (i+h) ≤ bias D N h * (∫ y, F y ∂P) +
      (2*overhead D N + cap N*cost D N + 2*cap N*tiny N) := by
    refine (mul_le_mul_of_nonneg_right hG' (p_pos D hj1).le).trans ?_
    rw [add_mul, bias, mul_assoc (p D N), mul_comm (p D N)]
    have hpos := rate_pos D h
    have hf := integral_nonneg (μ := P) hp.nn
    have ho := overhead_nn D N
    have hc := cap_nn N
    have ht := tiny_nn N
    have hm' := cost_nn D N
    exact add_le_add (mul_le_mul_of_nonneg_left (p_mono D hd.hN (mem_Ico.mp hj).1) (by positivity))
      (mul_le_of_le_one_right (by positivity) (p_le D hj1))
  change (∫ y, H y * X D (i+h) y ∂P) ≤ ((∫ y, H y ∂P) + ∫ y, G y ∂P) * p D (i+h) +
    2 * cap N / D.u (i+h) at av
  linarith only [av, hmain, hd.hcost, end_cost hd hj]

end ST.Lag
