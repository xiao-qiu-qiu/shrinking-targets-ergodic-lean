import STWeakEnergy

/-! Forward truncation on the probability space, including the one-sided maximal estimate. -/

open MeasureTheory Finset
noncomputable section
namespace ST.Weak

variable {Z : Type*} {T : Z → Z} {f : Z → ℝ} {N : ℕ} {b L t : ℝ}

/-- Keep a site only if both its height and the next `N` sites' total mass are small. -/
def cut (T : Z → Z) (f : Z → ℝ) (N : ℕ) (b L : ℝ) : Z → ℝ :=
  {z | f z ≤ b ∧ ∑ h ∈ range N, f (T^[h] z) ≤ L}.indicator f

lemma cut_nonneg (hf0 : ∀ z, 0 ≤ f z) (z : Z) : 0 ≤ cut T f N b L z := by
  unfold cut
  exact Set.indicator_nonneg (fun z _ => hf0 z) z

lemma cut_le (hf0 : ∀ z, 0 ≤ f z) (z : Z) : cut T f N b L z ≤ f z := by
  unfold cut
  exact Set.indicator_le_self' (fun z _ => hf0 z) z

lemma cut_active {z : Z} (h : cut T f N b L z ≠ 0) :
    f z ≤ b ∧ ∑ i ∈ range N, f (T^[i] z) ≤ L :=
  Set.mem_of_indicator_ne_zero h

lemma cut_local (hf0 : ∀ z, 0 ≤ f z) (z : Z) (h : cut T f N b L z ≠ 0) :
    ∑ i ∈ range N, cut T f N b L (T^[i] z) ≤ L :=
  (sum_le_sum fun _ _ => cut_le hf0 _).trans (cut_active h).2

/-- A site of the output whose selected inputs include a value above the height cutoff. -/
def heavy (T : Z → Z) (f : Z → ℝ) (X : ℕ → ℝ) (N : ℕ) (b : ℝ) : Set Z :=
  ⋃ n ∈ Ico N (2*N), {z | X n = 1 ∧ b < f (T^[n] z)}

section Measure
variable [MeasurableSpace Z] {μ : Measure Z}

lemma cut_integrable (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    Integrable (cut T f N b L) μ := by
  have hs : Integrable (fun z => ∑ i ∈ range N, f (T^[i] z)) μ :=
    integrable_finsetSum _ fun i _ => (hT.iterate i).integrable_comp_of_integrable hf
  exact hf.indicator₀ ((nullMeasurableSet_le hf.aemeasurable aemeasurable_const).inter
    (nullMeasurableSet_le hs.aemeasurable aemeasurable_const))

lemma heavy_bound (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (X : ℕ → ℝ)
    (hx : ∀ n, X n = 0 ∨ X n = 1) {M : ℝ} (hcount : ∑ n ∈ Ico N (2*N), X n ≤ M) :
    μ.real (heavy T f X N b) ≤ M * μ.real {z | b < f z} := by
  have hs : NullMeasurableSet {z | b < f z} μ := nullMeasurableSet_lt aemeasurable_const hf.aemeasurable
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcount measureReal_nonneg)
  rw [sum_mul]
  refine sum_le_sum fun n _ => ?_
  rcases hx n with h | h
  · simp [h]
  · simp only [h, true_and, one_mul]
    exact ((hT.iterate n).measureReal_preimage hs).le

lemma maximal_bound [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hf0 : ∀ z, 0 ≤ f z) (ht : 0 < t) :
    t * μ.real {z | (t : EReal) < birkhoffAverageSup T f z} ≤ ∫ z, f z ∂μ :=
  (mul_measureReal_lt_birkhoffAverageSup_le_integral μ hT hf t ht.le).trans
    (setIntegral_le_integral hf (ae_of_all _ hf0))

end Measure

lemma prefix_le (ht : 0 < t) {z : Z} (hz : ¬ (t : EReal) < birkhoffAverageSup T f z)
    (n : ℕ) : ∑ i ∈ range n, f (T^[i] z) ≤ t * n := by
  apply le_of_not_gt
  intro h
  apply hz
  rw [lt_birkhoffAverageSup_iff_lt_birkhoffSumSup ht.le, birkhoffSumSup, lt_iSup_iff]
  refine ⟨n, EReal.coe_pos.mpr ?_⟩
  simp only [birkhoffSum, Pi.sub_apply, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  exact sub_pos.mpr (by rwa [mul_comm])

private lemma future_le (hf0 : ∀ z, 0 ≤ f z) {z : Z}
    (hz : ∑ i ∈ range (3*N), f (T^[i] z) ≤ L) (n : ℕ) (hn : n ∈ Ico N (2*N)) :
    ∑ h ∈ range N, f (T^[h] (T^[n] z)) ≤ L := by
  have hs : Ico n (n+N) ⊆ range (3*N) := by
    intro i hi
    simp only [mem_Ico, mem_range] at hn hi ⊢
    omega
  calc
    _ = ∑ i ∈ Ico n (n+N), f (T^[i] z) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact sum_congr rfl fun h _ => by rw [← Function.iterate_add_apply, add_comm h n]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hf0 _).trans hz

private lemma mean_le {a : ℝ} (ha : 0 < a) (hN : 0 < N) (hf0 : ∀ z, 0 ≤ f z)
    {z : Z} (hz : ∑ i ∈ range (3*N), f (T^[i] z) ≤ 3*t*N) (b : ℝ) :
    ∑ n ∈ Ico N (2*N), (n : ℝ) ^ (-a) * cut T f N b (3*t*N) (T^[n] z) ≤
      3*t*(N : ℝ) ^ (1-a) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : Ico N (2*N) ⊆ range (3*N) := by
    intro i hi
    simp only [mem_Ico, mem_range] at hi ⊢
    omega
  have hsum : ∑ n ∈ Ico N (2*N), f (T^[n] z) ≤ 3*t*N :=
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hf0 _).trans hz
  calc
    _ ≤ ∑ n ∈ Ico N (2*N), (N : ℝ) ^ (-a) * f (T^[n] z) := by
      refine sum_le_sum fun n hn => ?_
      have hle : (N : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hN' hle (neg_nonpos.mpr ha.le))
        (cut_le hf0 _) (cut_nonneg hf0 _) (by positivity)
    _ ≤ (N : ℝ) ^ (-a) * (3*t*N) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hN', Real.rpow_one]
      ring

/-- Off the one-sided maximal exceptional set, the entire forward window of
every input to the shell lies in the initial `3N`-segment. -/
lemma shell_split {a U : ℝ} (ha : 0 < a) (ht : 0 < t) (hN : 0 < N)
    (hU : (N : ℝ) ^ (1-a) = U) (hf0 : ∀ z, 0 ≤ f z)
    (X : ℕ → ℝ) (hx : ∀ n, X n = 0 ∨ X n = 1) {z : Z}
    (hz : ¬ (t : EReal) < birkhoffAverageSup T f z)
    (hs : 4*t*U < ∑ n ∈ Ico N (2*N), X n * f (T^[n] z)) :
    z ∈ heavy T f X N (t*U) ∨
      t*U < ∑ n ∈ Ico N (2*N), (X n - (n : ℝ) ^ (-a)) *
        cut T f N (t*U) (3*t*N) (T^[n] z) := by
  have hpre : ∑ i ∈ range (3*N), f (T^[i] z) ≤ 3*t*N := by
    refine (prefix_le ht hz (3*N)).trans ?_
    push_cast
    exact le_of_eq (by ring)
  by_cases h : z ∈ heavy T f X N (t*U)
  · exact Or.inl h
  right
  have he (n : ℕ) (hn : n ∈ Ico N (2*N)) :
      X n * cut T f N (t*U) (3*t*N) (T^[n] z) = X n * f (T^[n] z) := by
    rcases hx n with hx0 | hx1
    · rw [hx0, zero_mul, zero_mul]
    have hb : f (T^[n] z) ≤ t*U :=
      le_of_not_gt fun hgt => h (Set.mem_iUnion₂.mpr ⟨n, hn, hx1, hgt⟩)
    unfold cut
    rw [Set.indicator_of_mem]
    exact ⟨hb, future_le hf0 hpre n hn⟩
  have hm := mean_le ha hN hf0 hpre (t*U)
  rw [hU] at hm
  simp only [sub_mul, sum_sub_distrib]
  rw [sum_congr rfl he]
  linarith only [hs, hm]

end ST.Weak
