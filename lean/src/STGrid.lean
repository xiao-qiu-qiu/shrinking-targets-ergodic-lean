import STGridShell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Assemble the shell estimates for truncated characters and absorb the fixed
constant into an arbitrarily small loss of exponent. -/

noncomputable section
open Finset Filter

namespace ST
namespace Grid

private lemma truncated_sum (u : ℕ → ℝ) {M L : ℕ} (h : M < L) (θ : ℝ) :
    ∑ n ∈ Icc 1 M, (u n : ℂ) * e ((n : ℝ)*θ) =
      ∑ n ∈ Ico 1 L, term u M θ n := by
  have hs : Icc 1 M ⊆ Ico 1 L := fun n hn =>
    mem_Ico.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans_lt h⟩
  calc
    _ = ∑ n ∈ Icc 1 M, term u M θ n :=
      sum_congr rfl fun n hn => by rw [term, ite_eq_left (mem_Icc.mp hn).2]
    _ = _ := by
      refine sum_subset hs ?_
      intro n hn hnot
      exact ite_eq_right (fun hle => hnot (mem_Icc.mpr ⟨(mem_Ico.mp hn).1, hle⟩))

private lemma prefix_bound {u : ℕ → ℝ} (hu : ∀ n, 1 ≤ n → |u n| ≤ 1)
    {b : ℝ} (hb : 0 < b) (r₀ : ℕ)
    (hs : ∀ r ≥ r₀, ∀ M θ, let N := (2 : ℕ)^r
      ‖∑ n ∈ Ico N (2*N), term u M θ n‖ ≤ 56 * (N : ℝ)^b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ r₀, ∀ M θ,
      ‖∑ n ∈ Ico 1 (2^r), term u M θ n‖ ≤ C * ((2^r : ℕ) : ℝ)^b := by
  have hq := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hb)
  let C := max ((2^r₀ : ℕ) : ℝ) (56 / ((2 : ℝ)^b - 1))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC' : 56 ≤ C * ((2 : ℝ)^b - 1) := (div_le_iff₀ hq).mp (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro r hr M θ
  induction r, hr using Nat.le_induction with
  | base =>
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Ico 1 (2^r₀), (1 : ℝ) :=
        sum_le_sum fun n hn => term_bound M θ n (hu n (mem_Ico.mp hn).1)
      _ ≤ ((2^r₀ : ℕ) : ℝ) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.sub_le (2^r₀) 1
      _ ≤ C := le_max_left _ _
      _ ≤ _ := le_mul_of_one_le_right hC.le
        (Real.one_le_rpow (by exact_mod_cast one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))) hb.le)
  | succ r hr ih =>
    have h1 : 1 ≤ (2 : ℕ)^r := one_le_pow₀ (by decide)
    rw [pow_succ' (2 : ℕ), ← sum_Ico_consecutive (term u M θ) h1 (by omega)]
    refine (norm_add_le _ _).trans ((add_le_add ih (hs r hr M θ)).trans ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hC'
      (by positivity : 0 ≤ ((2^r : ℕ) : ℝ)^b)]

lemma assemble {u : ℕ → ℝ} (hu : ∀ n, 1 ≤ n → |u n| ≤ 1)
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hs : ∀ᶠ r : ℕ in atTop, ∀ M θ, let N := (2 : ℕ)^r
      ‖∑ n ∈ Ico N (2*N), term u M θ n‖ ≤ 56 * (N : ℝ)^b) :
    ∀ᶠ M : ℕ in atTop, ∀ θ : ℝ,
      ‖∑ n ∈ Icc 1 M, (u n : ℂ) * e ((n : ℝ)*θ)‖ ≤ (M : ℝ)^(b+t) := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hs
  obtain ⟨C, hC, hbound⟩ := prefix_bound hu hb r₀ hr₀
  have hlarge : ∀ᶠ M : ℕ in atTop, C * (2 : ℝ)^b ≤ (M : ℝ)^t :=
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (2^r₀), hlarge] with M hM hc
  intro θ
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  let r := Nat.log 2 M
  have hr : r₀ ≤ r := Nat.le_log_of_pow_le (by decide) hM
  have hl : M < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hupp : 2^(r+1) ≤ 2*M := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hm.ne')
  rw [truncated_sum u hl]
  calc
    _ ≤ C * ((2^(r+1) : ℕ) : ℝ)^b := hbound (r+1) (by omega) M θ
    _ ≤ C * (2 * (M : ℝ))^b := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hupp) hb.le) hC.le
    _ = C * (2 : ℝ)^b * (M : ℝ)^b := by
      rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    _ ≤ (M : ℝ)^t * (M : ℝ)^b := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [mul_comm, Real.rpow_add (by positivity)]

end Grid

theorem grid_to_multiplier {a γ : ℝ} (ha : 0<a) (ha1 : a<1) (hγ : 0<γ) (hg : γ<1-a)
    (X : ℕ→ℝ) (hx : ∀ n, X n=0 ∨ X n=1)
    (hgrid : ∀ᶠ r : ℕ in atTop, let N : ℕ := 2^r
      ∀ M ∈ Finset.range (2*N), ∀ j ∈ Finset.range (N^3), ∀ k ∈ Finset.range 4,
        (∑ n ∈ Finset.Ico N (2*N), gridWeight N M j k n * (X n - (n:ℝ)^(-a))) ≤
          10*(N:ℝ)^(1-a-γ))
    (hzero : ∀ᶠ r : ℕ in atTop, let N : ℕ := 2^r
      |∑ n ∈ Finset.Ico N (2*N), (X n - (n:ℝ)^(-a))| ≤ 10*(N:ℝ)^(1-a-γ)) :
    ∀ᶠ M : ℕ in atTop, ∀ θ : ℝ,
      ‖∑ n ∈ Finset.Icc 1 M, ((X n - (n:ℝ)^(-a) : ℝ) : ℂ) *
        (Real.fourierChar ((n:ℝ)*θ) : ℂ)‖ ≤ (M:ℝ)^(1-a-γ/2) := by
  let u := fun n => X n - (n : ℝ)^(-a)
  have hu : ∀ n, 1 ≤ n → |u n| ≤ 1 := Grid.centered_bound ⟨ha, ha1⟩ hx
  have hb : 0 < 1-a-γ := sub_pos.mpr hg
  rw [show 1-a-γ/2 = (1-a-γ)+γ/2 by ring]
  apply Grid.assemble hu hb (by positivity : 0 < γ/2)
  filter_upwards [hgrid, hzero] with r hw hz
  exact Grid.shell hu hb (by positivity : 0 < (2 : ℕ)^r) hw hz

end ST
