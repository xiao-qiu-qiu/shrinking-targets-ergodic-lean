import STMaxCount
import STDim
import STDimFinite
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! From the two moment estimates for the targets to all four conclusions
of Theorem 3. The event of full measure is common to all exponents and all
four conclusions, for each fixed set of indices. -/

open Filter Finset MeasureTheory Topology
open scoped Classical

namespace ST

/-- Counting, upper mass dimension, mass dimension and subcritical finiteness
from shell variance and a one-point estimate. -/
theorem fourier_counting_of_variance {a : ℝ} {u : ℕ → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (ha : 0 < a) (ha1 : a < 1) (L : ℕ) (I : ℕ → Set ℝ)
    (hI : ∀ n : ℕ, 1 ≤ n → I n ⊆ Set.Ico 0 1 ∧ volume.real (I n) = (n : ℝ) ^ (-a) ∧
      ∃ F : Finset (Set ℝ), F.card ≤ L ∧ (∀ J ∈ F, Set.OrdConnected J) ∧ I n = ⋃ J ∈ F, J)
    (hv : (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Ico N (2 * N) →
      (∫ y, (∑ n ∈ B, ((I n).indicator (fun _ => (1 : ℝ)) (Int.fract (u n * y)) -
        (n : ℝ) ^ (-a))) ^ 2 ∂ν) ≤ B.card * (N : ℝ) ^ (-a + ε)) ∧
      (∀ᶠ n : ℕ in atTop, ν.real {y | Int.fract (u n * y) ∈ I n} ≤ 2 * (n : ℝ) ^ (-a)))
    (A : Set ℕ) :
    let H (y : ℝ) : Set ℕ := {n | 1 ≤ n ∧ n ∈ A ∧ Int.fract (u n * y) ∈ I n}
    let count (B : Set ℕ) (M : ℕ) : ℝ := ((Icc 1 M).filter (· ∈ B)).card
    let S (M : ℕ) : ℝ := ∑ n ∈ Icc 1 M with n ∈ A, (n : ℝ) ^ (-a)
    let D (B : Set ℕ) (M : ℕ) : ℝ := Real.log (1 + count B M) / Real.log (M : ℝ)
    ∀ᵐ y ∂ν,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
        |count (H y) M - S M| ≤ (M : ℝ) ^ ε * Real.sqrt (1 + S M)) ∧
      limsup (D (H y)) atTop = max (limsup (D A) atTop - a) 0 ∧
      (∀ d : ℝ, Tendsto (D A) atTop (𝓝 d) →
        Tendsto (D (H y)) atTop (𝓝 (max (d - a) 0))) ∧
      (limsup (D A) atTop < a → (H y).Finite) := by
  intro H count S D
  -- The hypotheses only control the positive indices.
  let X (n : ℕ) (y : ℝ) :=
    if 1 ≤ n then (I n).indicator (fun _ => (1 : ℝ)) (Int.fract (u n * y)) else 0
  have hm (n : ℕ) : Measurable (X n) := by
    by_cases hn : 1 ≤ n
    · obtain ⟨F, _, hF, he⟩ := (hI n hn).2.2
      have hmeas : MeasurableSet (I n) := he.symm ▸
        F.measurableSet_biUnion (fun J hJ => (hF J hJ).measurableSet)
      simp only [X, ite_eq_left hn]
      exact (measurable_const.indicator hmeas).comp (measurable_id.const_mul (u n)).fract
    · simp only [X, ite_eq_right hn]
      exact measurable_const
  have hb (n : ℕ) (y : ℝ) : |X n y| ≤ 1 := by
    simp only [X, Set.indicator_apply]
    split_ifs <;> simp
  have hvar : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Ico N (2 * N) →
      (∫ y, (∑ n ∈ B, (X n y - (n : ℝ) ^ (-a))) ^ 2 ∂ν) ≤ B.card * (N : ℝ) ^ (-a + ε) := by
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hv.1 ε hε] with N hN h
    intro B hB
    have he (y : ℝ) : (∑ n ∈ B, (X n y - (n : ℝ) ^ (-a))) =
        ∑ n ∈ B, ((I n).indicator (fun _ => (1 : ℝ)) (Int.fract (u n * y)) -
          (n : ℝ) ^ (-a)) := by
      exact sum_congr rfl fun n hn => by
        simp only [X, ite_eq_left (hN.trans (mem_Ico.mp (hB hn)).1)]
    simp_rw [he]
    exact h B hB
  have hsum (y : ℝ) (M : ℕ) : (∑ n ∈ Icc 1 M with n ∈ A, X n y) = count (H y) M := by
    unfold count
    rw [sum_filter, natCast_card_filter]
    refine sum_congr rfl fun n hn => ?_
    have hpos := (mem_Icc.mp hn).1
    by_cases hA : n ∈ A <;> simp [H, X, hpos, hA, Set.indicator_apply]
  have hf : ∀ᵐ y ∂ν, limsup (D A) atTop < a → (H y).Finite := by
    by_cases hd : limsup (D A) atTop < a
    · have hfin := ae_finite_inter_of_limsup_logCount_lt (μ := ν) (A := A) (a := a) (C := 2)
        (fun y => {n | Int.fract (u n * y) ∈ I n}) hd hv.2
      filter_upwards [hfin] with y hy
      exact fun _ => hy.subset fun _ hn => ⟨hn.2.2, hn.2.1⟩
    · exact Eventually.of_forall fun _ h => (hd h).elim
  filter_upwards [count_of_variance ha ha1 hm hb hvar A, hf] with y hy hfin
  have hcount : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      |count (H y) M - S M| ≤ (M : ℝ) ^ ε * Real.sqrt (1 + S M) := by
    intro ε hε
    filter_upwards [hy ε hε] with M hM
    rw [sum_sub_distrib, hsum] at hM
    exact hM
  exact ⟨hcount, limsup_logCount_eq (A := A) (H := H y) ha hcount,
    fun _ hd => tendsto_logCount (A := A) (H := H y) ha hcount hd, hfin⟩

end ST
