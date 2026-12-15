import STBadAverage
import STCountsInteger
import STGen

/-! Assembly of the Bernoulli counterexample from the count and generation estimates. -/

open Filter Finset MeasureTheory ProbabilityTheory Topology

namespace ST

/-- The count estimate is used only with gap exponent `1/2`. The Bernoulli
law and observable are fixed before the parameter `y` is selected. -/
theorem bad_of_count_and_active {a : ℝ} {η : ℕ → ℝ}
    (hcount : ∀ u : ℕ → ℕ, (∀ n, 1 ≤ n → 0 < u n) →
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        1 + c * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (u (n + 1) : ℝ) / u n) →
      ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∃ c : ℝ, 0 < c ∧
        ∀ᶠ M : ℕ in atTop,
          (((Icc 1 M).filter (fun n => Int.fract ((u n : ℝ) * y) < (n : ℝ) ^ (-a))).card : ℝ) ≤
            c * (M : ℝ) ^ (1 - a))
    (hactive : ∃ u A B : ℕ → ℕ,
      (∀ n, 0 < u n) ∧ StrictMono u ∧
      (∀ n, 1 ≤ n → 1 + η n ≤ (u (n + 1) : ℝ) / u n) ∧
      (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        1 + c * (n : ℝ) ^ (-δ) ≤ (u (n + 1) : ℝ) / u n) ∧
      (∀ g, 0 < A g) ∧ (∀ g, 0 < B g) ∧
      ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ᶠ g : ℕ in atTop,
        ∃ C : Finset ℕ, (A g : ℝ) * 2 ^ (3 * g) ≤ (C.card : ℝ) ∧
          (∀ i ∈ C, ∀ j ∈ C, i < j → i + B g ≤ j) ∧
          ∀ i ∈ C, g ≤ i ∧ ((i + B g : ℕ) : ℝ) ^ (1 - a) ≤
            4 * (A g : ℝ) *
              (((Ico i (i + B g)).filter
                (fun n => Int.fract ((u n : ℝ) * y) < (n : ℝ) ^ (-a))).card : ℝ)) :
    ∃ u : ℕ → ℕ, (∀ n, 0 < u n) ∧ StrictMono u ∧
      (∀ n, 1 ≤ n → 1 + η n ≤ (u (n + 1) : ℝ) / u n) ∧
      (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        1 + c * (n : ℝ) ^ (-δ) ≤ (u (n + 1) : ℝ) / u n) ∧
      ∃ p : ℕ → unitInterval,
        let μ := Measure.infinitePi (fun i : ℕ × ℤ => bernoulliMeasure true false (p i.1))
        let T := fun (z : (ℕ × ℤ) → Bool) (i : ℕ × ℤ) => z (i.1, i.2 + 1)
        MeasurePreserving T μ μ ∧
        ∃ f : ((ℕ × ℤ) → Bool) → ℝ, (∀ z, 0 ≤ f z) ∧ Integrable f μ ∧
          ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∃ b : ℕ → ℕ,
            StrictMono b ∧ Set.range b =
              {n | 1 ≤ n ∧ Int.fract ((u n : ℝ) * y) < (n : ℝ) ^ (-a)} ∧
            ∀ᵐ z ∂μ, ∀ R : ℝ, ∃ᶠ K : ℕ in atTop,
              R < (∑ k ∈ range K, f (T^[b k] z)) / K := by
  obtain ⟨u, A, B, hu, hmono, hη, hgap, hA, hB, hcells⟩ := hactive
  refine ⟨u, hu, hmono, hη, hgap, Bern.p A B, Bern.measurePreserving_T A B,
    Bern.f A B, Bern.f_nonneg A B, Bern.integrable_f hA hB, ?_⟩
  have hbound := hcount u (fun n _ => hu n) (hgap (1 / 2) (by norm_num))
  filter_upwards [hbound, hcells] with y hy hcy
  exact Bad.ae_unbounded_averages
    (P := fun n => Int.fract ((u n : ℝ) * y) < (n : ℝ) ^ (-a)) hA hB hy hcy

/-- Theorem 2. For every prescribed vanishing relative gap, a single Bernoulli
shift and a fixed nonnegative integrable function give unbounded upper averages
along the hits for almost every parameter and almost every shift point. -/
theorem bernoulli_counterexample {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (hlim : Tendsto η atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, (∀ n, 0 < u n) ∧ StrictMono u ∧
      (∀ n, 1 ≤ n → 1 + η n ≤ (u (n + 1) : ℝ) / u n) ∧
      (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        1 + c * (n : ℝ) ^ (-δ) ≤ (u (n + 1) : ℝ) / u n) ∧
      ∃ p : ℕ → unitInterval,
        let μ := Measure.infinitePi (fun i : ℕ × ℤ => bernoulliMeasure true false (p i.1))
        let T := fun (z : (ℕ × ℤ) → Bool) (i : ℕ × ℤ) => z (i.1, i.2 + 1)
        MeasurePreserving T μ μ ∧
        ∃ f : ((ℕ × ℤ) → Bool) → ℝ, (∀ z, 0 ≤ f z) ∧ Integrable f μ ∧
          ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∃ b : ℕ → ℕ,
            StrictMono b ∧ Set.range b =
              {n | 1 ≤ n ∧ Int.fract ((u n : ℝ) * y) < (n : ℝ) ^ (-a)} ∧
            ∀ᵐ z ∂μ, ∀ R : ℝ, ∃ᶠ K : ℕ in atTop,
              R < (∑ k ∈ range K, f (T^[b k] z)) / K :=
  bad_of_count_and_active (fun _ hu hg => integer_count ha ha1 hu hg)
    (active_generations ha ha1 η hη hlim)

end ST
