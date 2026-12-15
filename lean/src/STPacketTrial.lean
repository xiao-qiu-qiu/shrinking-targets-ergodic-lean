import STDiv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Mixed-radix trials. Each winning digit certifies hits throughout its half-open interval. -/

noncomputable section
open Finset
open scoped Classical

namespace ST.Packet

def Slice (b j : ℕ) (x : ℝ) : Prop := j ≤ (b : ℝ) * x ∧ (b : ℝ) * x < j + 1

lemma split_slice {a b i j : ℕ} {x : ℝ} (hj : j < b)
    (h : Slice (a * b) (b * i + j) x) : Slice a i x ∧ Slice b j (a * x - i) := by
  unfold Slice at *
  push_cast at h
  have hj' : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt hj
  refine ⟨⟨le_of_mul_le_mul_left ?_ hb, lt_of_mul_lt_mul_left ?_ hb.le⟩, ⟨?_, ?_⟩⟩
  · linarith only [h.1, Nat.cast_nonneg (α := ℝ) j]
  · linarith only [h.2, hj']
  · linarith only [h.1]
  · linarith only [h.2]

lemma fract_shift (a v i : ℕ) (x : ℝ) :
    Int.fract (((a * v : ℕ) : ℝ) * x) = Int.fract ((v : ℝ) * (a * x - i)) := by
  rw [show (v : ℝ) * (a * x - i) = ((a * v : ℕ) : ℝ) * x - ((v * i : ℕ) : ℝ)
    by push_cast; ring, Int.fract_sub_natCast]

lemma sum_blocks (a b : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (a * b), f k = ∑ i ∈ range a, ∑ j ∈ range b, f (b * i + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm b a]

def bit (p : Prop) : ℝ := if p then 1 else 0

lemma bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
lemma bit_le_one (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num

def hitSet (v : ℕ → ℕ) (n : ℕ) (x ε : ℝ) :=
  (range n).filter fun j => Int.fract ((v j : ℝ) * x) < ε

/-- `M` controls the internal gaps, `n` is the number of sites. -/
structure Trial (M s n : ℕ) (ε : ℝ) where
  b : ℕ
  pos : 0 < b
  v : ℕ → ℕ
  vpos : ∀ j < n, 0 < v j
  bound : ∀ j < n, 2 * v j ≤ b
  gap : ∀ j, j + 1 < n → (2*M+1) * v j ≤ 2*M * v (j+1)
  win : ℕ → Prop
  hits : ∀ j < b, win j → ∀ x, Slice b j x → 2^s ≤ (hitSet v n x ε).card

namespace Trial

variable {M s m n : ℕ} {ε : ℝ}

def prob (p : Trial M s n ε) : ℝ := (∑ j ∈ range p.b, bit (p.win j)) / p.b

lemma sum_bit (p : Trial M s n ε) :
    ∑ j ∈ range p.b, bit (p.win j) = (p.b : ℝ) * p.prob := by
  have := p.pos
  unfold prob
  field_simp

lemma prob_nonneg (p : Trial M s n ε) : 0 ≤ p.prob :=
  div_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (Nat.cast_nonneg _)

lemma prob_le_one (p : Trial M s n ε) : p.prob ≤ 1 := by
  have := p.pos
  rw [prob, div_le_iff₀ (by positivity)]
  exact (sum_le_sum fun j (_ : j ∈ range p.b) => bit_le_one (p.win j)).trans (by simp)

def join (p : Trial M s m ε) (q : Trial M s n ε) (hM : 0 < M) :
    Trial M s (m + n) ε where
  b := p.b * q.b
  pos := Nat.mul_pos p.pos q.pos
  v r := if r < m then p.v r else p.b * q.v (r - m)
  vpos r hr := by
    split
    · exact p.vpos _ ‹_›
    · exact Nat.mul_pos p.pos (q.vpos _ (by omega))
  bound r hr := by
    split
    next h => exact (p.bound r h).trans (Nat.le_mul_of_pos_right _ q.pos)
    next =>
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (q.bound _ (by omega))
  gap r hr := by
    by_cases h : r + 1 < m
    · rw [ite_eq_left (by omega : r < m), ite_eq_left h]
      exact p.gap _ h
    by_cases h' : r < m
    · rw [ite_eq_left h', ite_eq_right h]
      calc
        _ ≤ (2*M*2) * p.v r := Nat.mul_le_mul_right _ (by omega)
        _ = 2*M * (2 * p.v r) := Nat.mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _
          ((p.bound r h').trans (Nat.le_mul_of_pos_right _ (q.vpos _ (by omega))))
    · rw [ite_eq_right h', ite_eq_right h, show r + 1 - m = r - m + 1 by omega,
        Nat.mul_left_comm (2*M+1), Nat.mul_left_comm (2*M)]
      exact Nat.mul_le_mul_left _ (q.gap _ (by omega))
  win k := p.win (k / q.b) ∨ q.win (k % q.b)
  hits k hk hw x hx := by
    have hi := (Nat.div_lt_iff_lt_mul q.pos).mpr hk
    have hj := Nat.mod_lt k q.pos
    have hsplit := split_slice (a := p.b) (i := k / q.b) (x := x) hj
      (by rw [Nat.div_add_mod]; exact hx)
    rcases hw with h | h
    · refine (p.hits _ hi h x hsplit.1).trans (card_le_card ?_)
      intro r hr
      obtain ⟨hr, hh⟩ := mem_filter.mp hr
      have hr' := mem_range.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [ite_eq_left hr'] using hh⟩
    · refine (q.hits _ hj h _ hsplit.2).trans (card_le_card_of_injOn (m + ·) ?_ ?_)
      · intro r hr
        obtain ⟨hr, hh⟩ := mem_filter.mp hr
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left (mem_range.mp hr) _), ?_⟩
        simp only [ite_eq_right (by omega : ¬ m + r < m), Nat.add_sub_cancel_left,
          fract_shift p.b (q.v r) (k / q.b)]
        exact hh
      · exact fun _ _ _ _ h => Nat.add_left_cancel h

lemma prob_join (p : Trial M s m ε) (q : Trial M s n ε) (hM : 0 < M) :
    (p.join q hM).prob = p.prob + (1 - p.prob) * q.prob := by
  have row (i : ℕ) :
      ∑ j ∈ range q.b, bit ((p.join q hM).win (q.b * i + j)) =
        (q.b : ℝ) * bit (p.win i) + (1 - bit (p.win i)) * (q.b * q.prob) := by
    have eq : ∀ j ∈ range q.b, (p.join q hM).win (q.b * i + j) ↔ p.win i ∨ q.win j := by
      intro j hj
      simp only [join, Nat.mul_add_div q.pos, Nat.div_eq_of_lt (mem_range.mp hj), add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hj)]
    rw [sum_congr rfl (fun j hj => congrArg bit (propext (eq j hj)))]
    by_cases h : p.win i
    · simp [bit, h]
    · simp only [h, false_or, show bit False = 0 by simp [bit], mul_zero, zero_add,
        sub_zero, one_mul, sum_bit]
  have hp := p.pos
  have hq := q.pos
  change (∑ k ∈ range (p.b * q.b), bit ((p.join q hM).win k)) / ((p.b * q.b : ℕ) : ℝ) = _
  rw [sum_blocks]
  simp_rw [row]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, sum_bit, Nat.cast_mul, div_eq_iff (by positivity)]
  ring

/-- Repeat a packet in consecutive positions. The mixed-radix digit is a win if any
of its subdigits wins. -/
lemma repeat_trials (p : Trial M s M ε) (hM : 0 < M) {r : ℕ} (hr : 0 < r)
    (hsmall : (r : ℝ) * p.prob ≤ 1) :
    ∃ q : Trial M s (r * M) ε, (r : ℝ) * p.prob / 2 ≤ q.prob := by
  have hp := p.prob_nonneg
  induction r with
  | zero => omega
  | succ r ih =>
    rw [Nat.succ_mul]
    rw [Nat.cast_succ] at hsmall ⊢
    by_cases h : r = 0
    · subst r
      rw [zero_mul, zero_add, Nat.cast_zero]
      exact ⟨p, by linarith⟩
    have hle : (r : ℝ) * p.prob ≤ 1 := by linarith
    obtain ⟨q, hq⟩ := ih (Nat.pos_of_ne_zero h) hle
    refine ⟨q.join p hM, ?_⟩
    rw [prob_join]
    linarith only [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr p.prob_le_one),
      mul_le_mul_of_nonneg_right hle hp]

end Trial
end ST.Packet
