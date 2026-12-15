import STWalkLabels

/-! The original multigraph and the diagonal estimate after squaring. -/

open Finset
noncomputable section
namespace ST.Walk

variable {B : Finset ℕ} {u : ℕ → ℝ} {N p : ℕ} {T : ℝ}

def edges (u : ℕ → ℝ) (N : ℕ) (T : ℝ) : Graph where
  Label := ℕ × ℕ
  labels := Icc 1 (N ^ 40) ×ˢ Icc 1 (N ^ 40)
  left := Prod.fst
  right := Prod.snd
  weight a i j :=
    if |(a.1 : ℝ) * u i - (a.2 : ℝ) * u j| ≤ T then cost a.1 a.2 else 0

theorem edges_symm (u : ℕ → ℝ) (N : ℕ) (T : ℝ) (i j : ℕ) :
    (edges u N T).kernel i j = (edges u N T).kernel j i := by
  simp only [Graph.kernel, edges, sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  unfold cost
  rw [abs_sub_comm, mul_comm (Real.sqrt h)]

private lemma single_row (hgap : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 2 * T < |u i - u j|)
    (i h k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ B, if |(h : ℝ) * u i - (k : ℝ) * u j| ≤ T then cost h k else 0) ≤ cost h k := by
  by_cases he : ∃ j ∈ B, |(h : ℝ) * u i - (k : ℝ) * u j| ≤ T
  · obtain ⟨j, hj, hj'⟩ := he
    rw [sum_eq_single_of_mem j hj, ite_eq_left hj']
    intro l hl hlj
    refine ite_eq_right fun hl' => (hgap l hl j hj hlj).not_ge ?_
    calc
      _ ≤ (k : ℝ) * |u l - u j| :=
        le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hk)
      _ = |(k : ℝ) * u l - (k : ℝ) * u j| := by
        have habs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
        rw [← mul_sub, abs_mul, habs]
      _ ≤ |(k : ℝ) * u l - h * u i| + |(h : ℝ) * u i - k * u j| := abs_sub_le _ _ _
      _ ≤ _ := by rw [abs_sub_comm, two_mul]; exact add_le_add hl' hj'
  · rw [sum_eq_zero fun j hj => ite_eq_right fun h' => he ⟨j, hj, h'⟩]
    exact cost_nonneg _ _

theorem edges_valid (hN : 2 ≤ N) (hT : 0 < T)
    (hgap : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 2 * T < |u i - u j|) :
    (edges u N T).Valid B u N T 1 where
  size := by
    rintro ⟨h, k⟩ ha
    rw [mul_one]
    exact mem_product.mp ha
  nonneg := by
    intro a _ i _ j _
    simp only [edges]
    split
    · exact cost_nonneg _ _
    · exact le_rfl
  row := by
    rintro ⟨h, k⟩ ha i _
    exact single_row hgap i h k (mem_Icc.mp (mem_product.mp ha).2).1
  near := by
    rintro ⟨h, k⟩ _ i _ j _ hw
    simp only [edges] at hw ⊢
    split at hw
    · rename_i hnear
      exact hnear.trans (le_mul_of_one_le_right hT.le
        (one_le_pow₀ (Nat.one_le_cast.mpr (by omega : 1 ≤ N))))
    · exact (hw rfl).elim
  count := by
    intro v hv
    have hsub : (edges u N T).dividing v ⊆ v.divisors ×ˢ v.divisors := by
      rintro ⟨h, k⟩ ha
      obtain ⟨_, hh, hk⟩ := mem_filter.mp ha
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hh, hv.ne'⟩,
        Nat.mem_divisors.mpr ⟨hk, hv.ne'⟩⟩
    refine (card_le_card hsub).trans ?_
    change (v.divisors ×ˢ v.divisors).card ≤ _
    rw [card_product, mul_one, sq]

private lemma label_eq {a b : ℕ} {x E : ℝ} (hE : 0 ≤ E) (hx : E < x)
    (h : |(a : ℝ) * x - (b : ℝ) * x| ≤ E) : a = b := by
  have hx0 := hE.trans hx.le
  have hlower (c d : ℕ) (hcd : c < d) : x ≤ (d : ℝ) * x - (c : ℝ) * x := by
    have hcast : (c : ℝ) + 1 ≤ d := by exact_mod_cast hcd
    linarith [mul_le_mul_of_nonneg_right hcast hx0]
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (hx.not_ge ((hlower _ _ hab).trans h₂)).elim
  · exact hab
  · exact (hx.not_ge ((hlower _ _ hab).trans h₁)).elim

namespace Graph

variable {G : Graph}

private lemma Valid.diagonal_label (h : G.Valid B u N T p) (hT : 0 < T)
    {i : ℕ} (hi : i ∈ B) (hlarge : T * (N : ℝ) ^ (41 * p) < u i)
    (a : G.Label) (ha : a ∈ G.labels) :
    G.weight a i i ≤ ∑ v ∈ Icc 1 (N ^ (40 * p)),
      if G.left a ∣ v ∧ G.right a ∣ v then (v : ℝ)⁻¹ else 0 := by
  have hn (v : ℕ) (_ : v ∈ Icc 1 (N ^ (40 * p))) :
      0 ≤ if G.left a ∣ v ∧ G.right a ∣ v then (v : ℝ)⁻¹ else 0 := by
    split <;> positivity
  by_cases hw : G.weight a i i = 0
  · rw [hw]
    exact sum_nonneg hn
  have heq := label_eq (by positivity) hlarge (h.near a ha i hi i hi hw)
  refine le_trans ?_ (single_le_sum hn (h.size a ha).1)
  have hrow := (single_le_sum (h.nonneg a ha i hi) hi).trans (h.row a ha i hi)
  simpa only [heq, dvd_refl, and_self, ite_true, cost,
    Real.mul_self_sqrt (Nat.cast_nonneg _), one_div] using hrow

/-- On a closed walk the two positive integer products agree. Each of the
`2 * p` frequency labels then divides their common value. -/
theorem Valid.diagonal (h : G.Valid B u N T p) (hT : 0 < T)
    {i : ℕ} (hi : i ∈ B) (hlarge : T * (N : ℝ) ^ (41 * p) < u i) :
    G.kernel i i ≤ ∑ v ∈ Icc 1 (N ^ (40 * p)),
      (v.divisors.card : ℝ) ^ (2 * p) * (v : ℝ)⁻¹ := by
  refine (sum_le_sum (h.diagonal_label hT hi hlarge)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun v hv => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : ((G.dividing v).card : ℝ) ≤ (v.divisors.card : ℝ) ^ (2 * p) := by
    exact_mod_cast h.count v (mem_Icc.mp hv).1
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end Graph
end ST.Walk
