import STEnum
import STGoodDecay

/-! Zero-frequency normalization and conversion to the first `K` selected times. -/

open Finset Filter Topology
open scoped Classical

namespace ST
open Transfer

variable {a γ : ℝ} {X : ℕ → ℝ}

/-- The first positive hit has rank zero. -/
noncomputable def selectedTimes (X : ℕ → ℝ) : ℕ → ℕ :=
  Nat.nth (· ∈ {n | 1 ≤ n ∧ X n = 1})

theorem selected_mass_ratio (ha : 0 < a) (hg : 0 < γ)
    (hmult : ∀ᶠ M : ℕ in atTop, multiplierBound a γ X M) :
    Tendsto (fun M : ℕ => (∑ n ∈ Icc 1 M, X n) / mass a M) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (-γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hg).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hmult, eventually_gt_atTop (0 : ℕ)] with M hm hM
  have h := hm 0
  simp only [mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    Transfer.residual, sum_sub_distrib] at h
  have hpos := mass_pos ha hM
  rw [Real.dist_eq, div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine h.trans ?_
  rw [sub_eq_add_neg (1 - a) γ, Real.rpow_add (Nat.cast_pos.mpr hM), mul_comm]
  exact mul_le_mul_of_nonneg_left (mass_lower ha hM) (by positivity)

private lemma selected_filter_sum (hx : ∀ n, X n = 0 ∨ X n = 1) (M : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ Icc 1 M, X n * F n =
      ∑ n ∈ (Icc 1 M).filter (· ∈ {n | 1 ≤ n ∧ X n = 1}), F n := by
  rw [sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rcases hx n with h | h <;> simp [h, (mem_Icc.mp hn).1]

/-- The selector has infinitely many positive hits. -/
theorem selected_infinite (ha : 0 < a) (ha1 : a < 1) (hg : 0 < γ)
    (hx : ∀ n, X n = 0 ∨ X n = 1)
    (hmult : ∀ᶠ M : ℕ in atTop, multiplierBound a γ X M) :
    {n | 1 ≤ n ∧ X n = 1}.Infinite := by
  have ht : Tendsto (fun M : ℕ => ∑ n ∈ Icc 1 M, X n) atTop atTop := by
    refine ((selected_mass_ratio ha hg hmult).pos_mul_atTop one_pos
      (tendsto_mass ha ha1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    exact div_mul_cancel₀ _ (mass_pos ha hM).ne'
  intro hfin
  obtain ⟨M, hM⟩ := (ht.eventually_gt_atTop (hfin.toFinset.card : ℝ)).exists
  have he := selected_filter_sum hx M (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at he
  apply hM.not_ge
  rw [he, Nat.cast_le]
  exact card_le_card fun _ hn => hfin.mem_toFinset.mpr (mem_filter.mp hn).2

/-- Divide by the mass ratio and evaluate at the last hit of each nonempty prefix. -/
theorem selected_of_prefix (ha : 0 < a) (hx : ∀ n, X n = 0 ∨ X n = 1)
    (hinf : {n | 1 ≤ n ∧ X n = 1}.Infinite)
    (hratio : Tendsto (fun M : ℕ => (∑ n ∈ Icc 1 M, X n) / mass a M) atTop (𝓝 1))
    (F : ℕ → ℝ) {l : ℝ}
    (ht : Tendsto (fun M : ℕ => (∑ n ∈ Icc 1 M, X n * F n) / mass a M) atTop (𝓝 l)) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, F (selectedTimes X k)) / (K : ℝ))
      atTop (𝓝 l) := by
  obtain ⟨hb, -, -, hK⟩ := enum_prefixes hinf (fun _ hn => hn.1)
  have hb' : Tendsto (selectedTimes X) atTop atTop := hb.tendsto_atTop
  have h := (ht.div hratio one_ne_zero).comp hb'
  rw [div_one] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine h.congr' ?_
  filter_upwards [hb'.eventually_gt_atTop 0] with K hpos
  have he (u : ℕ → ℝ) : (∑ n ∈ Icc 1 (selectedTimes X K), X n * u n) =
      ∑ k ∈ range (K + 1), u (selectedTimes X k) := by
    unfold selectedTimes
    rw [selected_filter_sum hx, ← sum_image hb.injective.injOn, hK K]
    refine sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_filter]
  have hc := he (fun _ => 1)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at hc
  simp only [Function.comp_apply, Pi.div_apply,
    div_div_div_cancel_right₀ (mass_pos ha hpos).ne', he F, hc]

end ST
