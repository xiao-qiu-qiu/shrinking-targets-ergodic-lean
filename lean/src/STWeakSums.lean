import STWeakEnergy

/-! Geometric summation of the exceptional sets and truncated energies. -/

open MeasureTheory Finset Filter
noncomputable section
namespace ST.Weak

lemma dyadic_pow (k : ℕ) (b : ℝ) :
    ((2 ^ k : ℕ) : ℝ) ^ b = ((2 : ℝ) ^ b) ^ k := by
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

variable {t q x : ℝ}

private lemma geom_inj (hq : 1 < q) (hx : 0 ≤ x) (s : Finset ℕ) (e : ℕ → ℕ)
    (he : Set.InjOn e s) (w : ℕ → ℝ) (hw : ∀ i ∈ s, w i ≤ q⁻¹ ^ e i * x) :
    ∑ i ∈ s, w i ≤ geom q⁻¹ * x := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let M := s.sup e + 1
  calc
    _ ≤ ∑ j ∈ range M, q⁻¹ ^ j * x := by
      refine sum_le_sum_of_injOn e he ?_ hw (fun _ _ _ => by positivity)
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (geom_bound (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq) M) hx

/-- Sum the costs below `x` backwards from the last nonzero term. -/
private lemma large_geom (hq : 1 < q) (hx : 0 ≤ x) (K : ℕ) :
    (∑ k ∈ range K, if t * q ^ k < x then t * q ^ k else 0) ≤ geom q⁻¹ * x := by
  rw [← sum_filter]
  let s := (range K).filter (fun k => t * q ^ k < x)
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    have hm : t * q ^ m < x := (mem_filter.mp (s.max'_mem hs)).2
    have hle (i : ℕ) (hi : i ∈ s) : i ≤ m := le_max' s i hi
    refine geom_inj hq hx s (fun i => m-i) ?_ _ ?_
    · intro i hi j hj he
      have hi' := hle i hi
      have hj' := hle j hj
      change m - i = m - j at he
      omega
    · intro i hi
      calc
        _ = q⁻¹ ^ (m-i) * (t * q ^ m) := by
          have e : q ^ (m-i) * q ^ i = q ^ m := by rw [← pow_add, Nat.sub_add_cancel (hle i hi)]
          rw [inv_pow, ← e]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hm.le (by positivity)
  · change (∑ k ∈ s, t * q ^ k) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact mul_nonneg (geom_pos (inv_lt_one_of_one_lt₀ hq)).le hx

/-- Sum the square costs forwards from the first active scale. -/
private lemma small_geom (ht : 0 < t) (hq : 1 < q) (hx : 0 ≤ x) (K : ℕ)
    (y : ℕ → ℝ) (hy : ∀ k, 0 ≤ y k) (hyx : ∀ k, y k ≤ x)
    (hcut : ∀ k, y k ≠ 0 → x ≤ t * q ^ k) :
    ∑ k ∈ range K, y k ^ 2 / (t * q ^ k) ≤ geom q⁻¹ * x := by
  let s := (range K).filter (fun k => y k ≠ 0)
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have e : (∑ k ∈ s, y k ^ 2 / (t * q ^ k)) = ∑ k ∈ range K, y k ^ 2 / (t * q ^ k) := by
    refine sum_subset (filter_subset _ _) fun i hi h => ?_
    have hz : y i = 0 := by_contra fun hne => h (mem_filter.mpr ⟨hi, hne⟩)
    simp [hz]
  rw [← e]
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm : x ≤ t * q ^ m := hcut _ (mem_filter.mp (s.min'_mem hs)).2
    have hle (i : ℕ) (hi : i ∈ s) : m ≤ i := min'_le s i hi
    refine geom_inj hq hx s (fun i => i-m) ?_ _ ?_
    · intro i hi j hj he
      have hi' := hle i hi
      have hj' := hle j hj
      change i - m = j - m at he
      omega
    · intro i hi
      have he : q ^ (i-m) * q ^ m = q ^ i := by rw [← pow_add, Nat.sub_add_cancel (hle i hi)]
      calc
        _ ≤ (t * q ^ m * x) / (t * q ^ i) := by
          rw [sq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul ((hyx i).trans hm) (hyx i) (hy i) (by positivity)) (by positivity)
        _ = _ := by
          rw [inv_pow, ← he]
          field_simp
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact mul_nonneg (geom_pos (inv_lt_one_of_one_lt₀ hq)).le hx

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Z → ℝ}

lemma large_sum (hf : Integrable f μ) (hf0 : ∀ z, 0 ≤ f z) (t : ℝ) (hq : 1 < q) (K : ℕ) :
    ∑ k ∈ range K, t * q ^ k * μ.real {z | t * q ^ k < f z} ≤ geom q⁻¹ * ∫ z, f z ∂μ := by
  let E (k : ℕ) := {z | t * q ^ k < f z}
  let F (k : ℕ) := (E k).indicator (fun _ => t * q ^ k)
  have hs (k : ℕ) : NullMeasurableSet (E k) μ := nullMeasurableSet_lt aemeasurable_const hf.aemeasurable
  have hi (k : ℕ) (_ : k ∈ range K) : Integrable (F k) μ :=
    (integrable_const _).indicator₀ (hs k)
  calc
    _ = ∑ k ∈ range K, ∫ z, F k z ∂μ := by
      refine sum_congr rfl fun k _ => ?_
      unfold F
      rw [integral_indicator₀ (hs k), setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      rw [← integral_finsetSum _ hi, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ hi) (hf.const_mul _) fun z => ?_
      simpa only [F, E, Set.indicator, Set.mem_ofPred_eq] using large_geom (t := t) hq (hf0 z) K

omit [IsFiniteMeasure μ] in
lemma small_sum (hf : Integrable f μ) (hf0 : ∀ z, 0 ≤ f z) (ht : 0 < t) (hq : 1 < q)
    (K : ℕ) (g : ℕ → Z → ℝ) (hg : ∀ k, Integrable (g k) μ) (hg0 : ∀ k z, 0 ≤ g k z)
    (hgf : ∀ k z, g k z ≤ f z) (hcut : ∀ k z, g k z ≠ 0 → f z ≤ t * q ^ k) :
    ∑ k ∈ range K, (∫ z, g k z ^ 2 ∂μ) / (t * q ^ k) ≤ geom q⁻¹ * ∫ z, f z ∂μ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hb (k : ℕ) (z : Z) : g k z ≤ t * q ^ k := by
    by_cases h : g k z = 0
    · rw [h]
      positivity
    exact (hgf k z).trans (hcut k z h)
  have hi (k : ℕ) (_ : k ∈ range K) : Integrable (fun z => g k z ^ 2 / (t * q ^ k)) μ :=
    (sq_int (hg k) (hg0 k) (hb k)).div_const _
  simp_rw [← integral_div]
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hi) (hf.const_mul _) fun z => ?_
  exact small_geom ht hq (hf0 z) K (fun k => g k z) (fun k => hg0 k z)
    (fun k => hgf k z) (fun k => hcut k z)

/-- A uniform bound over finite initial segments suffices for a countable maximum. -/
lemma all_scales {D : ℝ} (E : ℕ → Set Z) (h : ∀ K : ℕ, μ.real (⋃ k ∈ range K, E k) ≤ D) :
    μ.real (⋃ k, E k) ≤ D := by
  let S (K : ℕ) := ⋃ k ∈ range K, E k
  have hm : Monotone S := by
    intro i j hij
    exact Set.iUnion₂_mono' fun k hk => ⟨k, range_mono hij hk, Set.Subset.rfl⟩
  have he : (⋃ k, E k) = ⋃ K, S K := by
    ext z
    simp only [S, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, hk⟩ => ⟨k+1, k, mem_range.mpr k.lt_succ_self, hk⟩,
      fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  rw [he]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hm)) h

end ST.Weak
