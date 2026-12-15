import Mathlib.Data.Nat.Nth
import Mathlib.Order.Interval.Finset.Nat

/-! Zero-based enumeration of an infinite set of positive times. -/

open Finset
open scoped Classical

namespace ST

/-- Convert between prefixes indexed by time and prefixes indexed by rank. -/
theorem enum_prefixes {H : Set ℕ} (hinf : H.Infinite) (hpos : ∀ n ∈ H, 1 ≤ n) :
    let b := Nat.nth (· ∈ H)
    StrictMono b ∧ Set.range b = H ∧
    (∀ M, (range ((Icc 1 M).filter (· ∈ H)).card).image b = (Icc 1 M).filter (· ∈ H)) ∧
    (∀ K, (range (K + 1)).image b = (Icc 1 (b K)).filter (· ∈ H)) := by
  let b := Nat.nth (· ∈ H)
  have hi : (Set.ofPred (· ∈ H)).Infinite := hinf
  have hr : Set.range b = H := Nat.range_nth_of_infinite hi
  have hc (M : ℕ) : ((Icc 1 M).filter (· ∈ H)).card = Nat.count (· ∈ H) (M + 1) := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext n
    simp only [mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hpos n h.2, h.1⟩, h.2⟩⟩
  have hM (M : ℕ) :
      (range ((Icc 1 M).filter (· ∈ H)).card).image b = (Icc 1 M).filter (· ∈ H) := by
    rw [hc]
    ext n
    rw [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hmem : b k ∈ H := Nat.nth_mem_of_infinite hi k
      exact ⟨⟨hpos _ hmem, Nat.lt_succ_iff.mp ((Nat.lt_nth_iff_count_lt hi).mp
        (mem_range.mp hk))⟩, hmem⟩
    · rintro ⟨⟨_, hn⟩, hnH⟩
      obtain ⟨k, rfl⟩ := (show n ∈ Set.range b from hr.symm ▸ hnH)
      exact ⟨k, mem_range.mpr ((Nat.lt_nth_iff_count_lt hi).mpr (Nat.lt_succ_iff.mpr hn)), rfl⟩
  refine ⟨Nat.nth_strictMono hi, hr, hM, fun K => ?_⟩
  have h := hM (b K)
  rw [hc, show Nat.count (· ∈ H) (b K + 1) = K + 1 from
    Nat.count_nth_succ_of_infinite hi K] at h
  exact h

end ST
