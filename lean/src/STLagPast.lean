import STLagData

/-! Conditional cancellation for the last pair, with the past represented by a
bounded function of the older hits. The exceptional past oscillation is shared
between the two period averages needed for the short lags. -/

open MeasureTheory Finset
noncomputable section
namespace ST.Lag

variable (D : Data)

def slow (N j : ℕ) := (shell N).filter fun m => m + step D N ≤ j

structure Past (N j : ℕ) (F : ℝ → ℝ) : Prop where
  meas : Measurable F
  nn : ∀ y, 0 ≤ F y
  bound : ∀ y, F y ≤ cap N
  depends : ∀ y z, (∀ m ∈ slow D N j, X D m y = X D m z) → F y = F z

def edge (i : ℕ) (r : ℝ) := hit (strips (D.E i) r) (D.u i)

def osc (N j : ℕ) (y : ℝ) := 2 * cap N * ∑ m ∈ slow D N j, edge D m (tiny N) y

variable {D} {N i j h : ℕ} {F : ℝ → ℝ}

lemma cap_nn (N : ℕ) : 0 ≤ cap N := by unfold cap; positivity
lemma tiny_nn (N : ℕ) : 0 ≤ tiny N := by unfold tiny; positivity
lemma cost_nn (D : Data) (N : ℕ) : 0 ≤ cost D N := mul_nonneg (by positivity) (tiny_nn N)
lemma overhead_nn (D : Data) (N : ℕ) : 0 ≤ overhead D N := by
  have h := cap_nn N
  have h' := cost_nn D N
  unfold overhead
  positivity

lemma Past.abs_le (hp : Past D N j F) (y : ℝ) : |F y| ≤ cap N := by
  rw [abs_of_nonneg (hp.nn y)]
  exact hp.bound y

lemma Past.int (hp : Past D N j F) : Integrable F P := bounded_int hp.meas hp.abs_le

lemma edge_int (D : Data) (i : ℕ) (r : ℝ) : Integrable (edge D i r) P :=
  hit_int (measurable_strips _ _) _

lemma edge_nn (D : Data) (i : ℕ) (r y : ℝ) : 0 ≤ edge D i r y := hit_nn _ _ _

lemma Past.edge_int (hp : Past D N j F) (i : ℕ) (r : ℝ) :
    Integrable (fun y => F y * edge D i r y) P :=
  (ST.Lag.edge_int D i r).bdd_mul hp.int.aestronglyMeasurable (c := cap N)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hp.abs_le y)

lemma edge_mass (hd : Ready D N) (hi : i ∈ shell N) {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ tiny N) :
    ∫ y, edge D i r y ∂P ≤ cost D N := by
  have h1 := hd.hN.trans (mem_Ico.mp hi).1
  have hcard : ((D.E i).card : ℝ) ≤ D.L := by exact_mod_cast (D.hc i h1).1
  refine (hit_mean_le (measurable_strips _ _) (D.hu i h1)).trans ?_
  have h2 : volume.real (strips (D.E i) r) ≤ D.L * (2 * tiny N) := by
    refine (volume_strips _ hr).trans ?_
    gcongr
  have h3 := hd.large i hi
  unfold cost
  simp only [div_eq_mul_inv] at h3 ⊢
  linarith only [h2, h3]

lemma osc_nn (D : Data) (N j : ℕ) (y : ℝ) : 0 ≤ osc D N j y :=
  mul_nonneg (mul_nonneg (by norm_num) (cap_nn _)) (sum_nonneg fun _ _ => edge_nn _ _ _ _)

lemma osc_int (D : Data) (N j : ℕ) : Integrable (osc D N j) P :=
  (integrable_finsetSum _ (fun m _ => edge_int D m (tiny N))).const_mul _

lemma osc_mass (hd : Ready D N) (j : ℕ) : ∫ y, osc D N j y ∂P ≤ overhead D N := by
  unfold osc overhead
  rw [integral_const_mul, integral_finsetSum _ (fun m _ => edge_int D m (tiny N)),
    mul_assoc (2 * cap N) (N : ℝ)]
  have hcard : (slow D N j).card ≤ N := (card_filter_le _ _).trans (shell_card N).le
  calc
    _ ≤ 2 * cap N * ∑ _m ∈ slow D N j, cost D N := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ hm =>
        edge_mass hd (mem_filter.mp hm).1 (tiny_nn _) le_rfl) (mul_nonneg (by norm_num) (cap_nn _))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have h1 := cost_nn D N
      have h2 := cap_nn N
      gcongr

lemma Past.vary (hp : Past D N j F) (hd : Ready D N) (hi : i ∈ shell N)
    (y t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hclose : j ≤ i + gap D N) :
    |F (y + t / D.u i) - F y| ≤ osc D N j y := by
  have hu := D.hu i (hd.hN.trans (mem_Ico.mp hi).1)
  by_cases h : ∀ m ∈ slow D N j, X D m (y + t / D.u i) = X D m y
  · rw [hp.depends _ _ h, sub_self, abs_zero]
    exact osc_nn _ _ _ _
  push Not at h
  obtain ⟨m,hm,hm'⟩ := h
  obtain ⟨hm1, hm2⟩ := mem_filter.mp hm
  have h1 := hd.hN.trans (mem_Ico.mp hm1).1
  have hm3 : m + gap D N ≤ i := by unfold step at hm2; omega
  have hratio : D.u m * (t / D.u i) ≤ tiny N := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (D.hu m h1).le ht.2) hu.le).trans
      (hd.sep m hm1 i hi hm3)
  have he : (↑(D.u m * y) : Tor) ∈ strips (D.E m) (tiny N) := by
    by_contra hh
    exact hm' (hit_stable (D.hc m h1).2 (D.hu m h1) (div_nonneg ht.1.le hu.le) hratio hh)
  have he' : edge D m (tiny N) y = 1 := Set.indicator_of_mem he (fun _ => (1 : ℝ))
  have hsum : 1 ≤ ∑ m ∈ slow D N j, edge D m (tiny N) y :=
    he'.symm.le.trans (single_le_sum (fun _ _ => edge_nn _ _ _ _) hm)
  exact (abs_sub _ _).trans ((add_le_add (hp.abs_le _) (hp.abs_le _)).trans (by
    rw [← two_mul]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (cap_nn N)) hsum))

end ST.Lag
