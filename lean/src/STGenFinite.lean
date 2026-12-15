import STCells
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Realize one generation by a finite extension, with an exceptional set of
Lebesgue measure at most `exp (-g)`. -/

noncomputable section
open Finset Filter Topology MeasureTheory
open scoped ENNReal

namespace ST.Packet

def Many (a : ℝ) (g A B : ℕ) (u : ℕ → ℕ) (y : ℝ) : Prop :=
  ∃ C : Finset ℕ, (A : ℝ) * 2^(3*g) ≤ (C.card : ℝ) ∧ Separated B C ∧
    ∀ i ∈ C, g ≤ i ∧ Active a A B u y i

private def tile (T k : ℕ) : Set ℝ := Set.Ico ((k : ℝ) / T) (((k : ℝ) + 1) / T)

private lemma tile_mem {T k : ℕ} (hT : 0 < T) {y : ℝ} : y ∈ tile T k ↔ Slice T k y := by
  rw [tile, Set.mem_Ico, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity), mul_comm y]
  rfl

private lemma tile_cover {T : ℕ} (hT : 0 < T) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∃ k ∈ range T, Slice T k y := by
  have hlo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg T) hy.1)
  refine ⟨⌊(T : ℝ) * y⌋₊, mem_range.mpr ?_, hlo, Nat.lt_floor_add_one _⟩
  have h := hlo.trans_lt (mul_lt_mul_of_pos_left hy.2 (by positivity : (0 : ℝ) < T))
  rw [mul_one] at h
  exact_mod_cast h

private lemma tiles_volume {T : ℕ} (hT : 0 < T) (F : Finset ℕ) :
    volume (⋃ k ∈ F, tile T k) ≤ ENNReal.ofReal ((F.card : ℝ) / T) := by
  refine (measure_biUnion_finset_le F (tile T)).trans ?_
  have he (k : ℕ) : volume (tile T k) = ENNReal.ofReal (1 / (T : ℝ)) := by
    rw [tile, Real.volume_Ico]
    congr 1
    ring
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity), sum_const, nsmul_eq_mul,
    mul_one_div]

private lemma small_count {T : ℕ} {W : ℕ → Finset ℕ} (hT : 0 < T) {H K : ℝ} {g : ℕ}
    (hH : 4*K ≤ H) (hg : (g : ℝ) ≤ K)
    (h : ∑ k ∈ range T, cost (W k) ≤ (T : ℝ) * Real.exp (-H/2)) :
    (((range T).filter (fun k => ((W k).card : ℝ) < K)).card : ℝ) / T ≤
      Real.exp (-(g : ℝ)) := by
  let F := (range T).filter fun k => ((W k).card : ℝ) < K
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-K))
  calc
    _ = ∑ _k ∈ F, Real.exp (-K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ F, cost (W k) := by
      apply sum_le_sum
      intro k hk
      exact Real.exp_le_exp.mpr (neg_le_neg (mem_filter.mp hk).2.le)
    _ ≤ ∑ k ∈ range T, cost (W k) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    _ ≤ (T : ℝ) * Real.exp (-H/2) := h
    _ ≤ (T : ℝ) * Real.exp (-(g : ℝ) + -K) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hg, hH])) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

variable {a : ℝ} {ρ : ℕ → ℝ}

/-- Every continuation of `Q` preserves the conclusion for this generation. -/
structure Step (a : ℝ) (g : ℕ) (P : Prefix ρ) where
  Q : Prefix ρ
  ext : P.Ext Q
  length : g+1 ≤ Q.len
  A : ℕ
  B : ℕ
  apos : 0 < A
  bpos : 0 < B
  bad : Set ℝ
  small : volume bad ≤ ENNReal.ofReal (Real.exp (-(g : ℝ)))
  good : ∀ u : ℕ → ℕ, (∀ n < Q.len, u n = Q.u n) →
    ∀ y ∈ Set.Ico (0 : ℝ) 1, y ∉ bad → Many a g A B u y

lemma step_exists (ha : 0 < a) (ha1 : a < 1) (hρ : Tendsto ρ atTop (𝓝 0))
    (g : ℕ) (P : Prefix ρ) : Nonempty (Step a g P) := by
  obtain ⟨R, he, hr⟩ := P.pad (le_max_left P.len (g+1))
  obtain ⟨A, B, S, q, hA, hB, hsep, hs, hsum⟩ := plan ha ha1 hρ g R.len
  obtain ⟨Q, he', _, ⟨G⟩⟩ := build_grid (q := q) R hsep
    (fun i hi => ⟨(hs i hi).1, (hs i hi).2.2⟩)
  let K : ℝ := (A : ℝ) * 2^(3*g)
  let F := (range G.T).filter fun k => ((G.W k).card : ℝ) < K
  have hg : (g : ℝ) ≤ K := (by exact_mod_cast hA.le : (g : ℝ) ≤ A).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have hK : 4*K ≤ ∑ i ∈ S, q i := by unfold K; rwa [← mul_assoc]
  have hlen : g + 1 ≤ Q.len := le_trans (by rw [hr]; exact le_max_right _ _) he'.1
  refine ⟨Q, he.trans he', hlen, A, B, Nat.zero_lt_of_lt hA, hB,
    ⋃ k ∈ F, tile G.T k, ?_, ?_⟩
  · exact (tiles_volume G.pos F).trans (ENNReal.ofReal_le_ofReal (small_count G.pos hK hg G.bound))
  intro u hu y hy hgood
  obtain ⟨k, hk, hslice⟩ := tile_cover G.pos hy
  refine ⟨G.W k, ?_, ?_, ?_⟩
  · exact le_of_not_gt fun h => hgood (Set.mem_iUnion₂.mpr
      ⟨k, mem_filter.mpr ⟨hk, h⟩, (tile_mem G.pos).mpr hslice⟩)
  · exact fun i hi j hj => hsep i (G.sub k hi) j (G.sub k hj)
  · intro i hi
    have hmem := G.sub k hi
    have hactive := G.valid k (mem_range.mp hk) y hslice i hi
    exact ⟨(hs i hmem).2.1, hactive.transfer fun n hn => hu n (hn.trans_le (G.ends i hmem))⟩

end ST.Packet
