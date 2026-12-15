import STScore
import STGridWeight
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The exceptional sets for all prefixes, both colours and every phase
of a cubic grid have summable mass along dyadic shells. -/

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace ST

def gridBad (a γ : ℝ) (N m : ℕ) (u : ℕ → ℝ) (S : ℕ → Set Tor) : Set ℝ :=
  ⋃ M ∈ range (2*N), ⋃ j ∈ range (N^3), ⋃ k ∈ range 4, ⋃ l ∈ range 2,
    {y | (N:ℝ)^8 ≤ stake N m u S (fun i => rate a γ N * gridWeight N M j k i) (paint N l) y}

variable {N m : ℕ} {a δ c b γ : ℝ} {u : ℕ → ℝ} {L : ℕ} {S : ℕ → Set Tor}
  {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma gridBad_prob (a γ : ℝ) (hn : 0 < N) (S : ℕ → Set Tor)
    (hf : ∀ t : ℝ, 1 < |t| → (∫ y, e (t*y) ∂ν) = 0)
    (hsep : ∀ l : ℕ, Spaced N m u (paint N l)) :
    ν.real (gridBad a γ N m u S) ≤ 16 / (N:ℝ)^4 := by
  unfold gridBad
  calc
    _ ≤ ∑ _M ∈ range (2*N), ∑ _j ∈ range (N^3), ∑ _k ∈ range 4, ∑ _l ∈ range 2,
        1 / (N:ℝ)^8 := by
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun M _ => ?_)
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j _ => ?_)
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun k _ => ?_)
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun l _ => ?_)
      exact stake_tail hn S hf (fun i => mul_nonneg (by unfold rate; positivity)
        (gridWeight_mem N M j k i).1) (hsep l)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_range]
      push_cast
      field_simp
      ring

lemma gridBad_ae (a γ : ℝ) (hg : Gaps δ c u) (hb : δ < b) (S : ℕ → Set Tor)
    (hf : ∀ t : ℝ, 1 < |t| → (∫ y, e (t*y) ∂ν) = 0) :
    ∀ᵐ y ∂ν, ∀ᶠ r : ℕ in atTop, let N : ℕ := 2^r
      y ∉ gridBad a γ N ⌈(N:ℝ)^b⌉₊ u S := by
  let D (r : ℕ) := gridBad a γ (2^r) ⌈((2^r:ℕ):ℝ)^b⌉₊ u S
  have ht : Tendsto (fun r : ℕ => (2:ℕ)^r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hs : Summable fun r => ν.real (D r) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (2^4)⁻¹)
        (by norm_num)).mul_left 16) ?_
    filter_upwards [ht.eventually (spaced_eventually hg hb)] with r hr
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (gridBad_prob a γ (by positivity : 0 < (2:ℕ)^r) S hf (hr _ (Nat.le_ceil _))).trans_eq ?_
    push_cast
    rw [div_eq_mul_inv, ← pow_mul, mul_comm r 4, pow_mul, inv_pow]
  have he : ENNReal.ofReal (∑' r, ν.real (D r)) = ∑' r, ν (D r) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact tsum_congr fun r => ofReal_measureReal (measure_ne_top _ _)
  exact ae_eventually_notMem (s := D) (by rw [← he]; exact ENNReal.ofReal_ne_top)

lemma grid_good (hs : Targets a L S) (hn : 0 < N) (hγ : 0 < γ)
    (hl : 8*Real.log N + 4 ≤ (N:ℝ)^γ) {y : ℝ} (hgood : y ∉ gridBad a γ N m u S)
    (hc : (∑ j ∈ range (2*N), (∑ i ∈ block N m j, sm N u S i y)^2) ≤
        (N:ℝ)^(2*(1-a)-8*γ))
    (herr : (∑ n ∈ Ico N (2*N), |hit u S n y - sm N u S n y|) ≤ (N:ℝ)^(1-a-γ))
    (M : ℕ) (hM : M ∈ range (2*N)) (j : ℕ) (hj : j ∈ range (N^3))
    (k : ℕ) (hk : k ∈ range 4) :
    (∑ n ∈ Ico N (2*N), gridWeight N M j k n * (hit u S n y - (n:ℝ)^(-a))) ≤
      10 * (N:ℝ)^(1-a-γ) := by
  let w := gridWeight N M j k
  have hw := gridWeight_mem N M j k
  let f n := w n * (sm N u S n y - (n:ℝ)^(-a))
  have hpart (l : ℕ) (hl' : l ∈ range 2) :
      (∑ t ∈ paint N l, ∑ n ∈ block N m t, f n) ≤ (N:ℝ)^(1-a-γ) := by
    refine score_colour hs hn hγ hl hw l y hc (lt_of_not_ge fun h => ?_)
    exact hgood (Set.mem_iUnion₂.mpr ⟨M,hM,Set.mem_iUnion₂.mpr ⟨j,hj,Set.mem_iUnion₂.mpr
      ⟨k,hk,Set.mem_iUnion₂.mpr ⟨l,hl',h⟩⟩⟩⟩)
  have hall := sum_le_sum hpart
  rw [paint_sum, block_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hall
  have hb (n : ℕ) (_ : n ∈ Ico N (2*N)) :
      w n * (hit u S n y - (n:ℝ)^(-a)) ≤ f n + 2 * |hit u S n y - sm N u S n y| := by
    have h : w n * (hit u S n y - sm N u S n y) ≤ 2 * |hit u S n y - sm N u S n y| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hw n).1).trans
        (mul_le_mul_of_nonneg_right (hw n).2 (abs_nonneg _))
    unfold f
    linarith
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  linarith only [hall,herr,show 0 ≤ (N:ℝ)^(1-a-γ) by positivity]

end ST
