import STCellsPrefix

/-! A finite exponential moment estimate, obtained by summing over nested grids. -/

noncomputable section
open Finset
open scoped Classical

namespace ST.Packet

def cost (C : Finset ℕ) : ℝ := Real.exp (-(C.card : ℝ))

variable {M s B : ℕ} {ε : ℝ}

def mark (C : Finset ℕ) (i : ℕ) (win : Prop) := if win then insert i C else C

private lemma mark_bound {C : Finset ℕ} {i : ℕ} (hi : i ∉ C) (win : Prop) :
    cost (mark C i win) ≤ (1 - bit win * (1/2)) * cost C := by
  by_cases h : win
  · have he : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    simp only [mark, bit, h, ite_true, cost, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [neg_add_rev, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.exp_pos _).le
  · simp [mark, bit, h]

private lemma row_bound (p : Trial M s B ε) {C : Finset ℕ} {i : ℕ} (hi : i ∉ C)
    {q : ℝ} (hq : q ≤ p.prob) :
    ∑ j ∈ range p.b, cost (mark C i (p.win j)) ≤
      (p.b : ℝ) * Real.exp (-q/2) * cost C := by
  calc
    _ ≤ ∑ j ∈ range p.b, (1 - bit (p.win j) * (1/2)) * cost C :=
      sum_le_sum fun j _ => mark_bound hi _
    _ = (p.b : ℝ) * (1 - p.prob/2) * cost C := by
      rw [← sum_mul, sum_sub_distrib, ← sum_mul, p.sum_bit, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hq, Real.add_one_le_exp (-q/2)]) (by positivity)) (Real.exp_pos _).le

/-- A factor `w` between successive meshes is reserved for arbitrarily large jumps. -/
def update (W : ℕ → Finset ℕ) (w i : ℕ) (p : Trial M s B ε) (k : ℕ) :=
  mark (W (k / p.b / w)) i (p.win (k % p.b))

private lemma grid_bound (W : ℕ → Finset ℕ) {T w i : ℕ} (hw : 0 < w)
    (p : Trial M s B ε) (hi : ∀ k, i ∉ W k) {q H : ℝ} (hq : q ≤ p.prob)
    (h : ∑ k ∈ range T, cost (W k) ≤ (T : ℝ) * Real.exp (-H/2)) :
    ∑ k ∈ range (T*w*p.b), cost (update W w i p k) ≤
      ((T*w*p.b : ℕ) : ℝ) * Real.exp (-(q+H)/2) := by
  have hwSum : ∑ l ∈ range (T*w), cost (W (l / w)) = (w : ℝ) * ∑ k ∈ range T, cost (W k) := by
    rw [sum_blocks, mul_sum]
    apply sum_congr rfl
    intro k _
    calc
      _ = ∑ _j ∈ range w, cost (W k) := by
        apply sum_congr rfl
        intro j hj
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (mem_range.mp hj), add_zero]
      _ = _ := by simp
  rw [sum_blocks]
  calc
    _ ≤ ∑ l ∈ range (T*w), (p.b : ℝ) * Real.exp (-q/2) * cost (W (l / w)) := by
      apply sum_le_sum
      intro l _
      refine le_trans (le_of_eq ?_) (row_bound p (hi (l / w)) hq)
      apply sum_congr rfl
      intro j hj
      simp only [update, Nat.mul_add_div p.pos, Nat.div_eq_of_lt (mem_range.mp hj), add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hj)]
    _ ≤ (p.b : ℝ) * Real.exp (-q/2) * (w * ((T : ℝ) * Real.exp (-H/2))) := by
      rw [← mul_sum, hwSum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = _ := by
      rw [show -(q+H)/2 = -q/2 + -H/2 by ring, Real.exp_add]
      push_cast
      ring

variable {a : ℝ} {ρ : ℕ → ℝ} {A : ℕ} {S : Finset ℕ} {q : ℕ → ℝ}

/-- The set `W k` of certified active cells is valid for every point of slice `k`. -/
structure Grid (a : ℝ) (A B : ℕ) (S : Finset ℕ) (q : ℕ → ℝ) (Q : Prefix ρ) where
  T : ℕ
  pos : 0 < T
  W : ℕ → Finset ℕ
  sub : ∀ k, W k ⊆ S
  ends : ∀ i ∈ S, i+B ≤ Q.len
  valid : ∀ k < T, ∀ y, Slice T k y → ∀ i ∈ W k, Active a A B Q.u y i
  bound : ∑ k ∈ range T, cost (W k) ≤ (T : ℝ) * Real.exp (-(∑ i ∈ S, q i)/2)

private lemma add_cell {P : Prefix ρ} (G : Grid a A B S q P) {i : ℕ} (hi : i ∉ S)
    (hstart : P.len ≤ i) (h : Playable a ρ A B i (q i)) :
    ∃ Q : Prefix ρ, P.Ext Q ∧ Q.len = i+B ∧ Nonempty (Grid a A B (insert i S) q Q) := by
  obtain ⟨w, Q, m, t, e, p, hw, he, hlen, hq, hactive⟩ := play P hstart G.pos h
  refine ⟨Q, he, hlen, ⟨G.T*w*p.b, Nat.mul_pos (Nat.mul_pos G.pos hw) p.pos,
    update G.W w i p, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    unfold update mark
    split
    · exact insert_subset_insert i (G.sub _)
    · exact (G.sub _).trans (subset_insert _ _)
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hlen.ge
    · exact (G.ends j hj).trans he.1
  · intro k hk y hy j hj
    have hk' := (Nat.div_lt_iff_lt_mul p.pos).mpr hk
    have hmod := Nat.mod_lt k p.pos
    have hs := split_slice (a := G.T*w) (i := k / p.b) (x := y) hmod
      (by rw [Nat.div_add_mod]; exact hy)
    have hs' := split_slice (a := G.T) (i := k / p.b / w) (x := y) (Nat.mod_lt (k / p.b) hw)
      (by rw [Nat.div_add_mod]; exact hs.1)
    have old (hj' : j ∈ G.W (k / p.b / w)) : Active a A B Q.u y j := by
      have ha := G.valid _ ((Nat.div_lt_iff_lt_mul hw).mpr hk') y hs'.1 j hj'
      exact ha.transfer fun n hn => he.2 n (hn.trans_le (G.ends j (G.sub _ hj')))
    unfold update mark at hj
    split at hj
    next hwin =>
      rcases mem_insert.mp hj with rfl | hj
      · exact hactive _ _ hmod hwin y hs.2
      · exact old hj
    next => exact old hj
  · rw [sum_insert hi]
    exact grid_bound G.W hw p (fun k hk => hi (G.sub k hk)) hq G.bound

theorem build_grid (P : Prefix ρ) (hsep : Separated B S)
    (h : ∀ i ∈ S, P.len ≤ i ∧ Playable a ρ A B i (q i)) :
    ∃ Q : Prefix ρ, P.Ext Q ∧
      (∀ n, P.len ≤ n → (∀ i ∈ S, i+B ≤ n) → Q.len ≤ n) ∧
      Nonempty (Grid a A B S q Q) := by
  induction S using induction_on_max with
  | empty =>
    exact ⟨P, Prefix.Ext.refl _, fun _ hn _ => hn,
      ⟨1, by decide, fun _ => ∅, by simp, by simp, by simp, by simp [cost]⟩⟩
  | insert i S hmax ih =>
    have hs : Separated B S := fun j hj k hk =>
      hsep j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    obtain ⟨R, he, hr, ⟨G⟩⟩ := ih hs (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨hi, hp⟩ := h i (mem_insert_self _ _)
    have hstart := hr i hi fun j hj =>
      hsep j (mem_insert_of_mem hj) i (mem_insert_self _ _) (hmax j hj)
    obtain ⟨Q, he', hlen, hG⟩ := add_cell G (fun h => (hmax _ h).false) hstart hp
    exact ⟨Q, he.trans he', fun _ _ hn => hlen.le.trans (hn i (mem_insert_self _ _)), hG⟩

end ST.Packet
