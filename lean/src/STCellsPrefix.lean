import STCellsPlan

/-! Extend a finite prefix by fillers or by a scaled trial. -/

noncomputable section
open Finset

namespace ST.Packet

def Active (a : ℝ) (A B : ℕ) (u : ℕ → ℕ) (y : ℝ) (i : ℕ) : Prop :=
  ((i+B : ℕ) : ℝ)^(1-a) ≤ 4 * (A : ℝ) *
    (((Ico i (i+B)).filter (fun n => Int.fract ((u n : ℝ)*y) < (n : ℝ)^(-a))).card : ℝ)

lemma Active.transfer {a : ℝ} {A B i : ℕ} {u v : ℕ → ℕ} {y : ℝ}
    (h : Active a A B u y i) (hv : ∀ n < i+B, v n = u n) : Active a A B v y i := by
  unfold Active at *
  have he : (Ico i (i+B)).filter (fun n => Int.fract ((v n : ℝ)*y) < (n : ℝ)^(-a)) =
      (Ico i (i+B)).filter (fun n => Int.fract ((u n : ℝ)*y) < (n : ℝ)^(-a)) := by
    apply filter_congr
    intro n hn
    rw [hv n (mem_Ico.mp hn).2]
  rwa [he]

structure Prefix (ρ : ℕ → ℝ) where
  len : ℕ
  u : ℕ → ℕ
  pos : ∀ n < len, 0 < u n
  gap : ∀ n, n + 1 < len → (1 + ρ n) * (u n : ℝ) ≤ (u (n+1) : ℝ)

variable {ρ : ℕ → ℝ}

namespace Prefix

def empty (ρ : ℕ → ℝ) : Prefix ρ where
  len := 0
  u _ := 0
  pos := by simp
  gap := by simp

def Ext (P Q : Prefix ρ) : Prop := P.len ≤ Q.len ∧ ∀ n < P.len, Q.u n = P.u n

lemma Ext.refl (P : Prefix ρ) : P.Ext P := ⟨le_rfl, fun _ _ => rfl⟩

lemma Ext.trans {P Q R : Prefix ρ} (h : P.Ext Q) (k : Q.Ext R) : P.Ext R :=
  ⟨h.1.trans k.1, fun n hn => (k.2 n (hn.trans_le h.1)).trans (h.2 n hn)⟩

/-- The next scale can be chosen to be a multiple of any mesh `T` already in use. -/
lemma attach (P : Prefix ρ) {B T : ℕ} (hT : 0 < T) (v : ℕ → ℕ) (hv : ∀ r < B, 0 < v r)
    (hgap : ∀ r, r + 1 < B → (1 + ρ (P.len+r)) * (v r : ℝ) ≤ (v (r+1) : ℝ)) :
    ∃ (w : ℕ) (Q : Prefix ρ), 0 < w ∧ P.Ext Q ∧ Q.len = P.len + B ∧
      ∀ r < B, Q.u (P.len+r) = T * w * v r := by
  obtain ⟨w, hw⟩ := exists_nat_gt (max 0 ((1 + ρ (P.len-1)) * (P.u (P.len-1) : ℝ)))
  have hw0 : 0 < w := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hw)
  let u := fun n => if n < P.len then P.u n else T * w * v (n-P.len)
  have hu (r : ℕ) : u (P.len+r) = T * w * v r := by
    simp [u]
  have hpos (n : ℕ) (hn : n < P.len+B) : 0 < u n := by
    unfold u
    split
    · exact P.pos _ ‹_›
    · exact Nat.mul_pos (Nat.mul_pos hT hw0) (hv _ (by omega))
  have hstep (n : ℕ) (hn : n+1 < P.len+B) :
      (1 + ρ n) * (u n : ℝ) ≤ (u (n+1) : ℝ) := by
    by_cases h : n+1 < P.len
    · simpa only [u, ite_eq_left h, ite_eq_left (by omega : n < P.len)] using P.gap n h
    by_cases h' : n < P.len
    · have hfirst := (le_max_right _ _).trans hw.le
      rw [show P.len - 1 = n by omega] at hfirst
      have hwle : w ≤ T * w * v 0 :=
        (Nat.le_mul_of_pos_left w hT).trans (Nat.le_mul_of_pos_right _ (hv 0 (by omega)))
      unfold u
      rw [ite_eq_left h', ite_eq_right h, show n+1-P.len = 0 by omega]
      exact hfirst.trans (by exact_mod_cast hwle)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h')
      rw [hu, Nat.add_assoc, hu, Nat.cast_mul, Nat.cast_mul (T*w), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hgap r (by omega)) (by positivity)
  refine ⟨w, ⟨P.len+B, u, hpos, hstep⟩, hw0, ⟨Nat.le_add_right _ _, ?_⟩, rfl,
    fun r _ => hu r⟩
  intro n hn
  exact ite_eq_left hn

lemma pad (P : Prefix ρ) {i : ℕ} (hi : P.len ≤ i) :
    ∃ Q : Prefix ρ, P.Ext Q ∧ Q.len = i := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨P, Ext.refl _, rfl⟩
  | succ i _ ih =>
    obtain ⟨Q, he, hq⟩ := ih
    obtain ⟨_, R, _, he', hr, _⟩ := Q.attach (B := 1) (T := 1) (by decide)
      (fun _ => 1) (by simp) (by simp)
    exact ⟨R, he.trans he', by omega⟩

end Prefix

private lemma scaled_active {a ε y : ℝ} {A B M s i t k j : ℕ} {u : ℕ → ℕ}
    (p : Trial M s B ε) (hu : ∀ r < B, u (i+r) = t * p.v r)
    (hfit : ((i+B : ℕ) : ℝ)^(1-a) ≤ 4 * (A : ℝ) * 2^s)
    (hrad : ∀ n ∈ Ico i (i+B), ε ≤ (n : ℝ)^(-a))
    (hj : j < p.b) (hwin : p.win j) (hs : Slice p.b j (t * y - k)) :
    Active a A B u y i := by
  unfold Active
  refine hfit.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  norm_cast
  refine (p.hits j hj hwin _ hs).trans (card_le_card_of_injOn (i + ·) ?_ ?_)
  · intro r hr
    obtain ⟨hr, hh⟩ := mem_filter.mp hr
    have hr' := mem_range.mp hr
    have hn : i+r ∈ Ico i (i+B) := mem_Ico.mpr (by omega)
    refine mem_filter.mpr ⟨hn, ?_⟩
    rw [hu r hr', fract_shift t (p.v r) k]
    exact hh.trans_le (hrad _ hn)
  · exact fun _ _ _ _ h => Nat.add_left_cancel h

lemma play {a q : ℝ} {A B i T : ℕ} (P : Prefix ρ) (hi : P.len ≤ i) (hT : 0 < T)
    (h : Playable a ρ A B i q) :
    ∃ (w : ℕ) (Q : Prefix ρ) (M s : ℕ) (ε : ℝ) (p : Trial M s B ε),
      0 < w ∧ P.Ext Q ∧ Q.len = i+B ∧ q ≤ p.prob ∧
      ∀ (k j : ℕ), j < p.b → p.win j → ∀ y, Slice p.b j ((T*w : ℕ) * y - k) →
        Active a A B Q.u y i := by
  obtain ⟨M, s, ε, p, hM, hp, hfit, hslow⟩ := h
  obtain ⟨R, hR, hr⟩ := P.pad hi
  have hgap (r : ℕ) (h : r+1 < B) : (1 + ρ (R.len+r)) * (p.v r : ℝ) ≤ (p.v (r+1) : ℝ) := by
    rw [hr]
    have hs := (hslow (i+r) (mem_Ico.mpr (by omega))).1
    apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_right hs 1) (Nat.cast_nonneg _))
    have hg : (2*(M : ℝ)+1) * p.v r ≤ 2*M * (p.v (r+1) : ℝ) := by exact_mod_cast p.gap r h
    field_simp
    linarith only [hg]
  obtain ⟨w, Q, hw, he, hlen, hu⟩ := R.attach hT p.v p.vpos hgap
  rw [hr] at hlen hu
  refine ⟨w, Q, M, s, ε, p, hw, hR.trans he, hlen, hp, ?_⟩
  intro k j hj hwin y hs
  exact scaled_active p hu hfit (fun n hn => (hslow n hn).2) hj hwin hs

end ST.Packet
