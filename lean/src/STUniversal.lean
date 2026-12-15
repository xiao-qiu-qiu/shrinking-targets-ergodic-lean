import STMultiplier
import STLag
import STSelected
import STNorm

/-! The universal ergodic theorem for the increasing sequence of hits. -/

noncomputable section
open MeasureTheory Filter Finset Topology
open scoped ENNReal Classical
namespace ST

private theorem endpoint_bounds {a δ c : ℝ} {u : ℕ → ℝ} {L : ℕ} {S : ℕ → Set Tor}
    (ha : 0 < a) (hg : Gaps δ c u) (hs : Targets a L S) :
    ∀ᵐ y ∂volume.restrict (Set.Icc (0:ℝ) 1),
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, let N : ℕ := 2^k
        (∑ n ∈ Ico N (2*N), hit u S n y) ≤ C * (N:ℝ)^(1-a)) →
      δ = 0 ∧ a < 1/2 → ShellBounds a (fun n => hit u S n y) := by
  by_cases he : δ = 0 ∧ a < 1/2
  · have hρ : 1 < 1+c := lt_add_of_pos_right _ hg.pos
    have hgap (n : ℕ) (hn : 1 ≤ n) : 1+c ≤ u (n+1) / u n := by
      simpa only [he.1, neg_zero, Real.rpow_zero, mul_one] using hg.gap n hn
    obtain ⟨ρ,κ,hr,hk,hcorr⟩ := lacunary_lag ha he.2 hρ u hg.positive hgap L S hs.size hs.cuts
    filter_upwards [hcorr] with y hy
    intro hcount _
    obtain ⟨D,hD,hb⟩ := hy hcount
    obtain ⟨C,hC,hc⟩ := hcount
    refine ⟨ρ,κ,max C D,hr,hk,hC.trans_le (le_max_left _ _), ?_, ?_⟩
    · intro k h N hh
      have hr0 : 0 < ρ := zero_lt_one.trans hr
      exact (hb k h hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · intro k
      exact (hc k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact ae_of_all _ fun _ _ h => (he h).elim

private lemma real_norm {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {T : Z → Z} (hT : MeasurePreserving T μ μ) (b : ℕ → ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hfin : p ≠ ⊤) (f : Z → ℝ) (hf : MemLp f p μ)
    (hae : ∀ᵐ z ∂μ, Tendsto (fun K : ℕ => (∑ k ∈ range K, f (T^[b k] z)) / (K:ℝ))
      atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z))) :
    Tendsto (fun K : ℕ => eLpNorm (fun z =>
      (∑ k ∈ range K, f (T^[b k] z)) / (K:ℝ) - (μ[f | MeasurableSpace.invariants T]) z) p μ)
      atTop (𝓝 0) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using norm_of_ae hT b hp hfin f hf
    (by simpa only [smul_eq_mul, inv_mul_eq_div] using hae)

private lemma complex_norm {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {T : Z → Z} (hT : MeasurePreserving T μ μ) (b : ℕ → ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hfin : p ≠ ⊤) (f : Z → ℂ) (hf : MemLp f p μ)
    (hae : ∀ᵐ z ∂μ, Tendsto (fun K : ℕ => (∑ k ∈ range K, f (T^[b k] z)) / (K:ℂ))
      atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z))) :
    Tendsto (fun K : ℕ => eLpNorm (fun z =>
      (∑ k ∈ range K, f (T^[b k] z)) / (K:ℂ) - (μ[f | MeasurableSpace.invariants T]) z) p μ)
      atTop (𝓝 0) := by
  have he (K : ℕ) (t : ℂ) : (K:ℝ)⁻¹ • t = t / (K:ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]
  simpa only [he] using norm_of_ae hT b hp hfin f hf (by simpa only [he] using hae)

/-- Theorem 1. Both scalar fields, the endpoint, and the universal quantifier
over systems use the same full-measure event and the same enumeration.
Index `0` denotes the first positive hit. -/
theorem universal_ergodic {a δ c : ℝ} {u : ℕ → ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hd : 0 ≤ δ) (hd1 : δ < 1) (hc : 0 < c)
    (hu : ∀ n : ℕ, 1 ≤ n → 0 < u n)
    (hg : ∀ n : ℕ, 1 ≤ n → 1 + c*(n:ℝ)^(-δ) ≤ u (n+1) / u n)
    (L : ℕ) (I : ℕ → Set ℝ)
    (hI : ∀ n : ℕ, 1 ≤ n → I n ⊆ Set.Ico 0 1 ∧ volume.real (I n) = (n:ℝ)^(-a) ∧
      ∃ F : Finset (Set ℝ), F.card ≤ L ∧ (∀ J ∈ F, Set.OrdConnected J) ∧ I n = ⋃ J ∈ F, J) :
    ∀ᵐ y ∂volume.restrict (Set.Icc (0:ℝ) 1),
      let H : Set ℕ := {n | 1 ≤ n ∧ Int.fract (u n*y) ∈ I n}
      H.Infinite ∧ ∃ b : ℕ → ℕ, StrictMono b ∧ Set.range b = H ∧
        ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] (T : Z → Z),
          MeasurePreserving T μ μ → ∀ p : ℝ≥0∞, (1 < p ∨ (p = 1 ∧ δ = 0 ∧ a < 1/2)) →
          (∀ f : Z → ℝ, MemLp f p μ →
            (∀ᵐ z ∂μ, Tendsto (fun K : ℕ => (∑ k ∈ range K, f (T^[b k] z)) / (K:ℝ))
              atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z))) ∧
            (p ≠ ⊤ → Tendsto (fun K : ℕ => eLpNorm (fun z =>
              (∑ k ∈ range K, f (T^[b k] z)) / (K:ℝ) -
                (μ[f | MeasurableSpace.invariants T]) z) p μ) atTop (𝓝 0))) ∧
          (∀ f : Z → ℂ, MemLp f p μ →
            (∀ᵐ z ∂μ, Tendsto (fun K : ℕ => (∑ k ∈ range K, f (T^[b k] z)) / (K:ℂ))
              atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) z))) ∧
            (p ≠ ⊤ → Tendsto (fun K : ℕ => eLpNorm (fun z =>
              (∑ k ∈ range K, f (T^[b k] z)) / (K:ℂ) -
                (μ[f | MeasurableSpace.invariants T]) z) p μ) atTop (𝓝 0))) := by
  have hG : Gaps δ c u := ⟨hd,hd1,hc,hu,hg⟩
  have hS := targets_of_intervals a L I hI
  obtain ⟨η,hη,hM⟩ := multiplier_ae ha ha1 hG hS
  filter_upwards [hM,endpoint_bounds ha hG hS] with y hm hlag
  intro H
  let X n := hit u (fun i => repr01 ⁻¹' I i) n y
  have hx (n : ℕ) : X n = 0 ∨ X n = 1 := bit_cases _ _
  have he : {n | 1 ≤ n ∧ X n = 1} = H := by
    ext n
    by_cases h : Int.fract (u n*y) ∈ I n <;> simp [H, X, hit_repr, h]
  obtain ⟨hb,hr⟩ := selectedTimes_spec ha ha1 hη X hx hm.1
  have hi := selected_infinite ha ha1 hη hx hm.1
  refine ⟨he ▸ hi, selectedTimes X, hb, hr.trans he, ?_⟩
  intro Z _ μ _ T hT p hp
  have hp1 : 1 ≤ p := hp.elim (fun h => h.le) (fun h => h.1.ge)
  constructor
  · intro f hf
    have h := selected_ae_real_nth ha ha1 hη X hx hm.1 _ (hlag hm.2) μ T hT p hp f hf
    exact ⟨h, fun hfin => real_norm hT _ hp1 hfin f hf h⟩
  · intro f hf
    have h := selected_ae_nth ha ha1 hη X hx hm.1 _ (hlag hm.2) μ T hT p hp f hf
    exact ⟨h, fun hfin => complex_norm hT _ hp1 hfin f hf h⟩

end ST
