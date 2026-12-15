import STGood
import STWeak

/-! From the dyadic shell inequality to a weak maximal inequality for all prefixes. -/

open Finset Filter MeasureTheory

namespace ST

/-- The two dyadic estimates used by the endpoint argument, with common constants. -/
def ShellBounds (a : ℝ) (X : ℕ → ℝ) : Prop :=
  ∃ ρ κ C : ℝ, 1 < ρ ∧ 0 < κ ∧ 0 < C ∧
    (∀ k h : ℕ, let N : ℕ := 2 ^ k; h < N →
      |∑ n ∈ Ico N (2 * N - h), (X n - (n : ℝ) ^ (-a)) *
        (X (n + h) - ((n + h : ℕ) : ℝ) ^ (-a))| ≤
        C * ((N : ℝ) ^ (1 - a) * ρ ^ (-(h : ℤ)) + (N : ℝ) ^ (1 - 2 * a - κ))) ∧
    (∀ k : ℕ, let N : ℕ := 2 ^ k; (∑ n ∈ Ico N (2 * N), X n) ≤ C * (N : ℝ) ^ (1 - a))

namespace Endpoint
open Transfer

variable {a : ℝ} {X : ℕ → ℝ}

/-- Sum full shells through the one containing `M`. -/
private lemma dyadic_prefix (ha : 0 < a) (ha1 : a < 1) {t : ℝ} (ht : 0 < t)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hs : ∀ k : ℕ, let N := 2 ^ k; ∑ n ∈ Ico N (2 * N), u n ≤ t * (N : ℝ) ^ (1 - a))
    (M : ℕ) :
    (∑ n ∈ Icc 1 M, u n) / mass a M ≤ ((2 : ℝ) ^ (1 - a) / (2 ^ (1 - a) - 1)) * t := by
  let q := (2 : ℝ) ^ (1 - a)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (sub_pos.mpr ha1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq' := sub_pos.mpr hq
  have h (k : ℕ) : ∑ n ∈ Ico 1 (2 ^ k), u n ≤ (t / (q - 1)) * q ^ k := by
    induction k with
    | zero => simpa using (div_pos ht hq').le
    | succ k ih =>
      have hk : 1 ≤ (2 : ℕ) ^ k := one_le_pow₀ (by decide)
      have hs' : ∑ n ∈ Ico (2 ^ k) (2 * 2 ^ k), u n ≤ t * q ^ k := by
        simpa only [Weak.dyadic_pow] using hs k
      rw [pow_succ' (2 : ℕ), ← sum_Ico_consecutive u hk (show 2 ^ k ≤ 2 * 2 ^ k by omega)]
      refine (add_le_add ih hs').trans_eq ?_
      rw [pow_succ]
      field_simp
      ring
  by_cases hM : M = 0
  · subst M
    simp only [Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), sum_empty, zero_div]
    exact mul_nonneg (div_nonneg hq0.le hq'.le) ht.le
  have hM' := Nat.pos_of_ne_zero hM
  have htop : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨k, -, hk, hl⟩ := htop.exists_le_lt_succ (a := 0) (x := M) (by simpa)
  have hmass : q ^ k ≤ mass a M := by
    rw [show q ^ k = ((2 ^ k : ℕ) : ℝ) ^ (1 - a) from (Weak.dyadic_pow k _).symm]
    exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hk)
      (sub_nonneg.mpr ha1.le)).trans (mass_lower ha hM')
  rw [div_le_iff₀ (mass_pos ha hM')]
  calc
    _ ≤ ∑ n ∈ Ico 1 (2 ^ (k + 1)), u n := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hu i)
      intro i hi
      exact mem_Ico.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans_lt hl⟩
    _ ≤ _ := h (k + 1)
    _ = q / (q - 1) * t * q ^ k := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

universe u

variable {Z : Type u} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {T : Z → Z}

/-- The maximal bound holds for all prefixes normalized by the reference mass. -/
theorem prefix_weak (ha : 0 < a) (ha1 : a < 1) (hx : ∀ n, X n = 0 ∨ X n = 1)
    (h : ShellBounds a X) (hT : MeasurePreserving T μ μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : Z → ℝ, Integrable f μ → (∀ z, 0 ≤ f z) →
      ∀ t : ℝ, 0 < t →
      t * μ.real {z | ∃ M, t < orbitSum T X f M z / mass a M} ≤ D * ∫ z, f z ∂μ := by
  obtain ⟨ρ, κ, C, hr, hk, hc, hcorr, hcount⟩ := h
  obtain ⟨D, hD, hweak⟩ := shell_weak.{u} ha ha1 hr hk hc X hx hcorr hcount
  let q := (2 : ℝ) ^ (1 - a)
  let L := q / (q - 1)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (sub_pos.mpr ha1)
  have hL : 0 < L := div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq)
  refine ⟨L * D, mul_pos hL hD, ?_⟩
  intro f hf hf0 t ht
  have ht' := div_pos ht hL
  have hw := hweak μ T hT f hf hf0 _ ht'
  have hm : μ.real {z | ∃ M, t < orbitSum T X f M z / mass a M} ≤
      D * (∫ z, f z ∂μ) / (t / L) := by
    refine (measureReal_mono ?_).trans hw
    rintro z ⟨M, hM⟩
    by_contra hbad
    have hx0 (n : ℕ) : 0 ≤ X n := by rcases hx n with h | h <;> simp [h]
    have hp := dyadic_prefix ha ha1 ht' (fun n => X n * f (T^[n] z))
      (fun n => mul_nonneg (hx0 n) (hf0 _))
      (fun k => le_of_not_gt (fun hh => hbad ⟨k, hh⟩)) M
    change orbitSum T X f M z / mass a M ≤ L * (t / L) at hp
    rw [mul_div_cancel₀ _ hL.ne'] at hp
    exact hM.not_ge hp
  rw [le_div_iff₀ ht', ← mul_div_assoc, div_le_iff₀ hL] at hm
  linarith only [hm]

end Endpoint
end ST
