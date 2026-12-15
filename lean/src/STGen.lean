import STGenFinite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Stable extension of the integer sequence and almost sure abundance of active cells. -/

noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal

namespace ST
namespace Packet

private lemma build_generations {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∃ (u A B : ℕ → ℕ), (∀ n, 0 < u n) ∧
      (∀ n, (1 + ρ n) * (u n : ℝ) ≤ (u (n+1) : ℝ)) ∧
      (∀ g, 0 < A g) ∧ (∀ g, 0 < B g) ∧
      ∀ᵐ y ∂volume.restrict (Set.Icc (0:ℝ) 1), ∀ᶠ g : ℕ in atTop, Many a g (A g) (B g) u y := by
  let next := fun g (P : Prefix ρ) => Classical.choice (step_exists ha ha1 hρ g P)
  let P : ℕ → Prefix ρ := Nat.rec (Prefix.empty ρ) fun g R => (next g R).Q
  let stage := fun g => next g (P g)
  have hlen (g : ℕ) : g+1 ≤ (P (g+1)).len := (stage g).length
  have he (i j : ℕ) (h : i ≤ j) : (P i).Ext (P j) := by
    induction j, h using Nat.le_induction with
    | base => exact Prefix.Ext.refl _
    | succ j _ ih => exact ih.trans (stage j).ext
  let u := fun n => (P (n+1)).u n
  have hu (j n : ℕ) (h : n < (P j).len) : u n = (P j).u n := by
    rcases le_total j (n+1) with hj | hj
    · exact (he j (n+1) hj).2 n h
    · exact ((he (n+1) j hj).2 n (hlen n)).symm
  refine ⟨u, (fun g => (stage g).A), (fun g => (stage g).B),
    fun n => (P (n+1)).pos n (hlen n), ?_, fun g => (stage g).apos, fun g => (stage g).bpos, ?_⟩
  · intro n
    have h : n+1 < (P (n+2)).len := hlen (n+1)
    rw [hu (n+2) n (by omega), hu (n+2) (n+1) h]
    exact (P (n+2)).gap n h
  · have hsum : (∑' g : ℕ, volume (stage g).bad) ≠ ∞ :=
      ne_top_of_le_ne_top Real.summable_exp_neg_nat.tsum_ofReal_ne_top
        (tsum_le_tsum fun g => (stage g).small)
    have hbc := ae_eventually_notMem (s := fun g => (stage g).bad) hsum
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hbc] with y hy hy'
    filter_upwards [hy'] with g hg
    exact (stage g).good u (hu (g+1)) y hy hg

/-- A single null sequence dominating `η` and a positive multiple of every negative power. -/
private lemma slow_majorant (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (hlim : Tendsto η atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ (∀ n, 0 < ρ n) ∧ (∀ n, η n ≤ ρ n) ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c*(n:ℝ)^(-δ) ≤ ρ n := by
  let ρ := fun n : ℕ => η n + (1 + Real.log (n : ℝ))⁻¹
  have hlog (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hpos (n : ℕ) : 0 < 1 + Real.log (n : ℝ) := by linarith [hlog n]
  refine ⟨ρ, ?_, fun n => add_pos_of_nonneg_of_pos (hη n) (inv_pos.mpr (hpos n)),
    fun n => le_add_of_nonneg_right (inv_nonneg.mpr (hpos n).le), ?_⟩
  · have ht : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [ρ, Pi.inv_apply, add_zero] using hlim.add ht.inv_tendsto_atTop
  intro δ hδ
  refine ⟨δ / (1+δ), by positivity, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 1 ≤ (n : ℝ)^δ := Real.one_le_rpow hn' hδ.le
  have h2 := (le_div_iff₀ hδ).mp (Real.log_le_rpow_div hn0.le hδ)
  apply le_trans _ (le_add_of_nonneg_left (hη n))
  rw [Real.rpow_neg hn0.le, ← one_div (1 + Real.log (n : ℝ))]
  have := hpos n
  field_simp
  linarith only [h2, mul_le_mul_of_nonneg_left h1 hδ.le]

end Packet

/-- Integer dilation sequence with the prescribed gaps and almost surely many
disjoint active cells in every sufficiently late generation. -/
theorem active_generations {a : ℝ} (ha : 0<a) (ha1 : a<1) (η : ℕ→ℝ)
    (hη : ∀ n, 0 ≤ η n) (hlim : Tendsto η atTop (𝓝 0)) :
    ∃ (u A B : ℕ→ℕ), (∀ n, 0<u n) ∧ StrictMono u ∧
      (∀ n, 1 ≤ n → 1+η n ≤ (u (n+1):ℝ) / u n) ∧
      (∀ δ : ℝ, 0<δ → ∃ c:ℝ, 0<c ∧ ∀ n:ℕ, 1 ≤ n →
        1+c*(n:ℝ)^(-δ) ≤ (u (n+1):ℝ)/u n) ∧
      (∀ g, 0 < A g) ∧ (∀ g, 0 < B g) ∧
      ∀ᵐ y ∂volume.restrict (Set.Icc (0:ℝ) 1), ∀ᶠ g : ℕ in atTop, ∃ C : Finset ℕ,
        (A g:ℝ)*2^(3*g) ≤ (C.card:ℝ) ∧
        (∀ i ∈ C, ∀ j ∈ C, i<j → i+B g ≤ j) ∧
        (∀ i ∈ C, g ≤ i ∧ ((i+B g:ℕ):ℝ)^(1-a) ≤ 4*(A g:ℝ)*
          (((Finset.Ico i (i+B g)).filter
            (fun n => Int.fract ((u n:ℝ)*y) < (n:ℝ)^(-a))).card:ℝ)) := by
  obtain ⟨ρ, hρ, hp, hηρ, hd⟩ := Packet.slow_majorant η hη hlim
  obtain ⟨u, A, B, hu, hgap, hA, hB, hmany⟩ := Packet.build_generations ha ha1 hρ
  have hratio (n : ℕ) : 1 + ρ n ≤ (u (n+1):ℝ) / u n :=
    (le_div_iff₀ (by exact_mod_cast hu n : (0:ℝ) < u n)).mpr (hgap n)
  refine ⟨u, A, B, hu, strictMono_nat_of_lt_succ ?_, ?_, ?_, hA, hB, hmany⟩
  · intro n
    have h := lt_of_lt_of_le (lt_add_of_pos_right 1 (hp n)) (hratio n)
    rw [lt_div_iff₀ (by exact_mod_cast hu n : (0:ℝ) < u n), one_mul] at h
    exact_mod_cast h
  · exact fun n _ => (add_le_add_right (hηρ n) _).trans (hratio n)
  · intro δ hδ
    obtain ⟨c, hc, hc'⟩ := hd δ hδ
    exact ⟨c, hc, fun n hn => (add_le_add_right (hc' n hn) _).trans (hratio n)⟩

end ST
