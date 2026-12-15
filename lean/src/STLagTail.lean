import STLagTest
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Union bounds and Borel–Cantelli for the two signs, all displacements and
all residue classes of a shell. -/

open MeasureTheory Finset Filter
noncomputable section
namespace ST.Lag

variable (D : Data)

def colour (N h r : ℕ) := (window N h).filter fun i => i % step D N = r

def exceptional (N : ℕ) : Set ℝ :=
  ⋃ h ∈ range N, ⋃ r ∈ range (step D N),
    ({y | size D N ≤ score D N h 1 (colour D N h r) y} ∪
     {y | size D N ≤ score D N h (-1) (colour D N h r) y})

variable {D} {N h r : ℕ}

lemma colour_gap (i : ℕ) (hi : i ∈ colour D N h r) (j : ℕ) (hj : j ∈ colour D N h r)
    (hij : i < j) : i + step D N ≤ j := by
  have he : j ≡ i [MOD step D N] := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
  exact le_of_not_gt fun ht => hij.not_ge (he.le_of_lt_add ht)

lemma exceptional_mass (hd : Ready D N) : P.real (exceptional D N) ≤ 4/(N : ℝ) := by
  have hc := cap_pos hd.hN
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hd.hN
  have h0 : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one h1
  calc
    _ ≤ ∑ _h ∈ range N, ∑ _r ∈ range (step D N), (2/cap N + 2/cap N) := by
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun h _ => ?_)
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun r _ => ?_)
      have ha : colour D N h r ⊆ window N h := filter_subset _ _
      refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
      · exact tail_bound hd ha colour_gap (by norm_num)
      · exact tail_bound hd ha colour_gap (by norm_num)
    _ ≤ (N : ℝ) * (N * (2/cap N + 2/cap N)) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have := hd.hstep
      gcongr
    _ ≤ _ := by
      unfold cap
      field_simp
      nlinarith [pow_le_pow_right₀ h1 (show 0 ≤ 3 by decide)]

lemma step_pos (hd : Ready D N) : 0 < step D N := by
  have h : (0 : ℝ) < gap D N := lt_of_lt_of_le (by linarith [hd.hsize] : 0 < size D N)
    (Nat.le_ceil _)
  have h' : 0 < gap D N := by exact_mod_cast h
  unfold step
  positivity

lemma score_le (hd : Ready D N) {y : ℝ} {s : ℝ}
    (hy : ∀ r ∈ range (step D N), score D N h s (colour D N h r) y < size D N) :
    score D N h s (window N h) y ≤ 4 * (size D N)^2 := by
  have hmod (i : ℕ) (_ : i ∈ window N h) : i % step D N ∈ range (step D N) :=
    mem_range.mpr (Nat.mod_lt _ (step_pos hd))
  calc
    _ = ∑ r ∈ range (step D N), score D N h s (colour D N h r) y := by
      unfold score colour
      exact (sum_fiberwise_of_maps_to hmod _).symm
    _ ≤ ∑ _r ∈ range (step D N), size D N := sum_le_sum fun r hr => (hy r hr).le
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (step_bound D hd.hsize) (by linarith [hd.hsize])

lemma both_scores (hd : Ready D N) {y : ℝ} (hy : y ∉ exceptional D N) (hh : h < N) :
    score D N h 1 (window N h) y ≤ 4 * (size D N)^2 ∧
    score D N h (-1) (window N h) y ≤ 4 * (size D N)^2 := by
  constructor
  · exact score_le hd fun r hr => lt_of_not_ge fun he => hy (Set.mem_iUnion₂.mpr
      ⟨h, mem_range.mpr hh, Set.mem_iUnion₂.mpr ⟨r, hr, Or.inl he⟩⟩)
  · exact score_le hd fun r hr => lt_of_not_ge fun he => hy (Set.mem_iUnion₂.mpr
      ⟨h, mem_range.mpr hh, Set.mem_iUnion₂.mpr ⟨r, hr, Or.inr he⟩⟩)

lemma dyadic_top : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma ae_good (D : Data) : ∀ᵐ y ∂P, ∀ᶠ k : ℕ in atTop,
    Ready D (2^k) ∧ 4 ≤ size D (2^k) ∧ y ∉ exceptional D (2^k) := by
  have hr := dyadic_top.eventually (ready_eventually D)
  have ht : Tendsto (size D) atTop atTop :=
    (tendsto_rpow_atTop (eps_pos D)).comp tendsto_natCast_atTop_atTop
  have hsize := dyadic_top.eventually (ht.eventually (eventually_ge_atTop 4))
  have hsum : Summable (fun k : ℕ => P.real (exceptional D (2^k))) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left 4) ?_
    filter_upwards [hr] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    refine (exceptional_mass hk).trans ?_
    simp [div_eq_mul_inv]
  have hbc : (∑' k : ℕ, P (exceptional D (2^k))) ≠ ⊤ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hbc] with y hy
  filter_upwards [hr, hsize, hy] with k hk hs he
  exact ⟨hk, hs, he⟩

end ST.Lag
