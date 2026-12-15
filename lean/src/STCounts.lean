import STTargetVariance
import STCountsFromVariance

/-! Theorem 3 for a probability measure on the real line. -/

open Filter Finset MeasureTheory Topology
open scoped Classical

namespace ST

/-- For every fixed index set `A`, the Fourier decay and gap hypotheses imply
the counting estimate, the upper and ordinary mass dimension formulas, and
finiteness below the critical dimension, on a common set of full measure. -/
theorem fourier_counting {a δ c : ℝ} {u : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 ≤ δ) (hd1 : δ < 1) (hc : 0 < c)
    (hu : ∀ n : ℕ, 1 ≤ n → 0 < u n)
    (hg : ∀ n : ℕ, 1 ≤ n → 1 + c * (n : ℝ) ^ (-δ) ≤ u (n + 1) / u n)
    (L : ℕ) (I : ℕ → Set ℝ)
    (hI : ∀ n : ℕ, 1 ≤ n → I n ⊆ Set.Ico 0 1 ∧ volume.real (I n) = (n : ℝ) ^ (-a) ∧
      ∃ F : Finset (Set ℝ), F.card ≤ L ∧ (∀ J ∈ F, Set.OrdConnected J) ∧ I n = ⋃ J ∈ F, J)
    (hν : ∃ C : ℝ, ∀ t : ℝ, ‖∫ y, (Real.fourierChar (-(t * y)) : ℂ) ∂ν‖ ≤
      C * (Real.log (2 + |t|)) ^ (-((1 + a) / (1 - δ))))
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
      (limsup (D A) atTop < a → (H y).Finite) :=
  fourier_counting_of_variance ha ha1 L I hI
    (target_variance ha ha1 hd hd1 hc hu hg L I hI hν) A

end ST
