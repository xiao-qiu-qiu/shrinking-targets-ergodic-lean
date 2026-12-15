import STLagControl

/-! Almost-sure lag estimates for strictly lacunary real dilations. -/

open MeasureTheory
namespace ST

/-- The summable profile keeps the original gap ratio `ρ`.
The proof uses the saving `κ = (1 - 2*a)/8` and a shell count bound at
this particular parameter. All displacement and shell indices are uniform. -/
theorem lacunary_lag {a ρ : ℝ} (ha : 0 < a) (ha2 : a < 1/2) (hr : 1 < ρ)
    (u : ℕ → ℝ) (hu : ∀ n, 1 ≤ n → 0 < u n)
    (hg : ∀ n, 1 ≤ n → ρ ≤ u (n+1) / u n)
    (L : ℕ) (S : ℕ → Set Tor)
    (hm : ∀ n, 1 ≤ n → volume.real (S n) = (n : ℝ)^(-a))
    (hc : ∀ n, 1 ≤ n → ∃ E : Finset Tor, E.card ≤ L ∧ Cuts (S n) E) :
    let X (y : ℝ) (n : ℕ) := (S n).indicator (fun _ => (1 : ℝ)) (↑(u n*y) : Tor)
    ∃ ρ' κ : ℝ, 1 < ρ' ∧ 0 < κ ∧ ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, let N : ℕ := 2^k;
        (∑ n ∈ Finset.Ico N (2*N), X y n) ≤ C*(N : ℝ)^(1-a)) →
      ∃ C : ℝ, 0 < C ∧ ∀ k h : ℕ, let N : ℕ := 2^k;
        h < N → |∑ n ∈ Finset.Ico N (2*N-h), (X y n - (n : ℝ)^(-a)) *
          (X y (n+h) - ((n+h : ℕ) : ℝ)^(-a))| ≤
          C * ((N : ℝ)^(1-a) * ρ'^(-(h : ℤ)) + (N : ℝ)^(1-2*a-κ)) := by
  have hE (n : ℕ) : ∃ E : Finset Tor, 1 ≤ n → E.card ≤ L ∧ Cuts (S n) E := by
    by_cases hn : 1 ≤ n
    · obtain ⟨E,he⟩ := hc n hn
      exact ⟨E, fun _ => he⟩
    · exact ⟨∅, fun h => (hn h).elim⟩
  choose E he using hE
  let D : Lag.Data := ⟨a, ρ, u, S, E, L, ha, ha2, hr, hu, hg, hm, he⟩
  refine ⟨ρ, (1-2*a)/8, hr, Lag.eps_pos D, ?_⟩
  rw [← Lag.P_eq]
  exact Lag.ae_corr D

end ST
