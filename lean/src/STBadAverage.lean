import STEnum
import STBern
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! From active cells and an upper bound on the number of hits to unbounded
averages along the increasing enumeration of the hits. -/

open Filter Finset MeasureTheory
open scoped Classical

namespace ST.Bad

variable {A B : ℕ → ℕ} {a : ℝ} {P : ℕ → Prop} [DecidablePred P]

private theorem select_cells {Q : ℕ → Finset ℕ → Prop}
    (h : ∀ᶠ g in atTop, ∃ D, Q g D) :
    ∃ C : ℕ → Finset ℕ, ∀ᶠ g in atTop, Q g (C g) :=
  ⟨fun g => Classical.epsilon (Q g), h.mono fun _ hg => Classical.epsilon_spec hg⟩

/-- The active cells themselves witness hits at arbitrarily large times. -/
private theorem infinite_hits
    (hcells : ∀ᶠ g : ℕ in atTop, ∃ i : ℕ, g ≤ i ∧
      ((i + B g : ℕ) : ℝ) ^ (1 - a) ≤
        4 * (A g : ℝ) * (((Ico i (i + B g)).filter P).card : ℝ)) :
    {n | 1 ≤ n ∧ P n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨g, hg, i, hi, hmass⟩ := ((eventually_gt_atTop k).and hcells).exists
  have hM : 0 < ((i + B g : ℕ) : ℝ) := by exact_mod_cast (show 0 < i + B g by omega)
  have hcard : (0 : ℝ) < ((Ico i (i + B g)).filter P).card := by
    by_contra! h
    exact (Real.rpow_pos_of_pos hM (1 - a)).not_ge
      (hmass.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  obtain ⟨n, hn⟩ := card_pos.mp (Nat.cast_pos.mp hcard)
  obtain ⟨hn, hp⟩ := mem_filter.mp hn
  have hkn := (hg.trans_le hi).trans_le (mem_Ico.mp hn).1
  exact ⟨n, ⟨Nat.zero_lt_of_lt hkn, hp⟩, hkn⟩

/-- At a detected cell, `D` is the set of hits in the cell and `S` the entire
prefix through its right endpoint. The product estimate avoids dividing by `#D`. -/
private theorem average_gt {S D : Finset ℕ} {F : ℕ → ℝ} {c R : ℝ} {g L : ℕ}
    (hc : 0 < c) (hg : R * (4 * c) < g) (hS : 0 < S.card) (hsub : D ⊆ S)
    (hbound : (S.card : ℝ) ≤ c * (4 * (L : ℝ) * D.card))
    (hnonneg : ∀ n, 0 ≤ F n) (hspike : ∀ n ∈ D, (g : ℝ) * L ≤ F n) :
    R < (∑ n ∈ S, F n) / S.card := by
  have hs : (D.card : ℝ) * ((g : ℝ) * L) ≤ ∑ n ∈ S, F n := by
    calc
      _ = ∑ _n ∈ D, (g : ℝ) * L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ D, F n := sum_le_sum hspike
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnonneg n
  have hS' : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS
  rw [lt_div_iff₀ hS']
  apply (mul_lt_mul_iff_right₀ (show 0 < 4 * c by positivity)).mp
  calc
    4 * c * (R * S.card) = R * (4 * c) * S.card := by ring
    _ < (g : ℝ) * S.card := mul_lt_mul_of_pos_right hg hS'
    _ ≤ (g : ℝ) * (c * (4 * (L : ℝ) * D.card)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 4 * c * ((D.card : ℝ) * ((g : ℝ) * L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

private theorem frequently_average_gt {c : ℝ} {F : ℕ → ℝ} {b : ℕ → ℕ}
    (hc : 0 < c) (hcount : ∀ᶠ M : ℕ in atTop,
      (((Icc 1 M).filter P).card : ℝ) ≤ c * (M : ℝ) ^ (1 - a))
    (hb : StrictMono b)
    (hM : ∀ M, (range ((Icc 1 M).filter P).card).image b = (Icc 1 M).filter P)
    (hK : ∀ K, (range (K + 1)).image b = (Icc 1 (b K)).filter P)
    (hnonneg : ∀ n, 0 ≤ F n)
    (hdet : ∀ᶠ g : ℕ in atTop, ∃ i : ℕ, g ≤ i ∧
      ((i + B g : ℕ) : ℝ) ^ (1 - a) ≤
        4 * (A g : ℝ) * (((Ico i (i + B g)).filter P).card : ℝ) ∧
      ∀ n ∈ Ico i (i + B g), (g : ℝ) * A g ≤ F n) (R : ℝ) :
    ∃ᶠ K : ℕ in atTop, R < (∑ k ∈ range K, F (b k)) / K := by
  rw [frequently_atTop']
  intro k
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcount
  have hlarge : ∀ᶠ g : ℕ in atTop, R * (4 * c) < g :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨g, hg, hgR, i, hgi, hmass, hspike⟩ :=
    ((eventually_ge_atTop (max 1 (max N (b k)))).and (hlarge.and hdet)).exists
  let M := i + B g
  let S := (Icc 1 M).filter P
  let D := (Ico i M).filter P
  have hbM : b k ≤ M := by unfold M; omega
  have hk : k < S.card := by
    have hsub : (range (k + 1)).image b ⊆ S := by
      rw [hK]
      exact filter_subset_filter _ (Icc_subset_Icc_right hbM)
    have h := card_le_card hsub
    rwa [card_image_of_injective _ hb.injective, card_range] at h
  refine ⟨S.card, hk, ?_⟩
  rw [← sum_image hb.injective.injOn, show (range S.card).image b = S from hM M]
  have hsub : D ⊆ S := by
    apply filter_subset_filter
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨by omega, hhi.le⟩
  exact average_gt hc hgR (Nat.zero_lt_of_lt hk) hsub
    ((hN M (by unfold M; omega)).trans (mul_le_mul_of_nonneg_left hmass hc.le))
    hnonneg fun n hn => hspike n (mem_filter.mp hn).1

/-- For a fixed parameter, select the cells before taking the almost-everywhere
statement on the shift space. The observable and the shift law depend only on `A,B`. -/
theorem ae_unbounded_averages (hA : ∀ g, 0 < A g) (hB : ∀ g, 0 < B g)
    (hcount : ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      (((Icc 1 M).filter P).card : ℝ) ≤ c * (M : ℝ) ^ (1 - a))
    (hactive : ∀ᶠ g : ℕ in atTop, ∃ C : Finset ℕ,
      (A g : ℝ) * 2 ^ (3 * g) ≤ (C.card : ℝ) ∧
      (∀ i ∈ C, ∀ j ∈ C, i < j → i + B g ≤ j) ∧
      ∀ i ∈ C, g ≤ i ∧ ((i + B g : ℕ) : ℝ) ^ (1 - a) ≤
        4 * (A g : ℝ) * (((Ico i (i + B g)).filter P).card : ℝ)) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ Set.range b = {n | 1 ≤ n ∧ P n} ∧
      ∀ᵐ z ∂Bern.μ A B, ∀ R : ℝ, ∃ᶠ K : ℕ in atTop,
        R < (∑ k ∈ range K, Bern.f A B (Bern.T^[b k] z)) / K := by
  obtain ⟨C, hC⟩ := select_cells hactive
  have hinf : {n | 1 ≤ n ∧ P n}.Infinite := by
    apply infinite_hits (A := A) (B := B) (a := a)
    filter_upwards [hC] with g hg
    have ha : 0 < (A g : ℝ) := Nat.cast_pos.mpr (hA g)
    have hpos : (0 : ℝ) < (C g).card := lt_of_lt_of_le (by positivity) hg.1
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨i, hg.2.2 i hi⟩
  obtain ⟨hb, hr, hM, hK⟩ := enum_prefixes hinf (fun _ hn => hn.1)
  have he (H : Set ℕ) (hH : H = {n | 1 ≤ n ∧ P n}) (M : ℕ) :
      (Icc 1 M).filter (· ∈ H) = (Icc 1 M).filter P := by
    apply filter_congr
    intro n hn
    subst H
    exact and_iff_right (mem_Icc.mp hn).1
  simp only [he _ rfl] at hM hK
  refine ⟨_, hb, hr, ?_⟩
  obtain ⟨c, hc, hbound⟩ := hcount
  filter_upwards [Bern.ae_spikes hA hB C (hC.mono fun _ h => ⟨h.1, h.2.1⟩)] with z hz
  intro R
  refine frequently_average_gt (A := A) (B := B)
    (F := fun n => Bern.f A B (Bern.T^[n] z)) hc hbound hb hM hK
    (fun _ => Bern.f_nonneg _ _ _) ?_ R
  filter_upwards [hC, hz] with g hg hsp
  obtain ⟨i, hi, hspike⟩ := hsp
  exact ⟨i, (hg.2.2 i hi).1, (hg.2.2 i hi).2, hspike⟩

end ST.Bad
