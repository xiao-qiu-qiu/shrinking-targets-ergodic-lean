import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A harmonic moment estimate by iterating the divisor convolution. -/

open Finset Filter
noncomputable section
namespace ST.Walk

private lemma divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hsub : (a * b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
    intro v hv
    obtain ⟨hdiv, hab⟩ := Nat.mem_divisors.mp hv
    obtain ⟨d, e, hd, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    exact mem_image.mpr ⟨(d, e), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd, left_ne_zero_of_mul hab⟩,
       Nat.mem_divisors.mpr ⟨he, right_ne_zero_of_mul hab⟩⟩, rfl⟩
  rw [← card_product]
  exact (card_le_card hsub).trans card_image_le

private def momentTerm (q v : ℕ) : ℝ := (v.divisors.card : ℝ) ^ q * (v : ℝ)⁻¹

private lemma momentTerm_mul_le (q a b : ℕ) :
    momentTerm q (a * b) ≤ momentTerm q a * momentTerm q b := by
  have h : ((a * b).divisors.card : ℝ) ≤ (a.divisors.card : ℝ) * b.divisors.card := by
    exact_mod_cast divisors_card_mul_le a b
  unfold momentTerm
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h q)
    (inv_nonneg.mpr (Nat.cast_nonneg (a * b)))).trans_eq ?_
  rw [Nat.cast_mul, mul_pow, mul_inv]
  ring

/-- The extra divisor is the choice of a factorization `v = a * b`.
Extending the hyperbola `a * b ≤ M` to the full square separates the two sums. -/
private lemma moment_step (q M : ℕ) :
    (∑ v ∈ Icc 1 M, momentTerm (q + 1) v) ≤ (∑ v ∈ Icc 1 M, momentTerm q v) ^ 2 := by
  let s := Icc 1 M
  let prodPair (x : ℕ × ℕ) := x.1 * x.2
  have hfiber (v : ℕ) (hv : v ∈ s) :
      momentTerm (q + 1) v = ∑ x ∈ s ×ˢ s with prodPair x = v, momentTerm q v := by
    obtain ⟨hv0, hvM⟩ := mem_Icc.mp hv
    have hanti : v.divisorsAntidiagonal = (s ×ˢ s).filter (fun x => prodPair x = v) := by
      rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (Nat.one_le_iff_ne_zero.mp hv0) hvM,
        ← Finset.Icc_succ_left_eq_Ioc]
      rfl
    rw [← hanti, ← Nat.map_div_right_divisors, sum_const, card_map, nsmul_eq_mul]
    unfold momentTerm
    rw [pow_succ]
    ring
  calc
    _ = ∑ x ∈ s ×ˢ s with prodPair x ∈ s, momentTerm q (prodPair x) := by
      rw [← sum_fiberwise_eq_sum_filter' (s ×ˢ s) s prodPair (momentTerm q)]
      exact sum_congr rfl hfiber
    _ ≤ ∑ x ∈ s ×ˢ s, momentTerm q (prodPair x) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
        unfold momentTerm
        positivity
    _ ≤ ∑ x ∈ s ×ˢ s, momentTerm q x.1 * momentTerm q x.2 :=
      sum_le_sum fun x _ => momentTerm_mul_le q x.1 x.2
    _ = _ := by rw [sum_product, sq, sum_mul_sum]

private lemma moment_le_harmonic (q M : ℕ) :
    (∑ v ∈ Icc 1 M, momentTerm q v) ≤ (1 + Real.log M) ^ (2 ^ q : ℕ) := by
  induction q with
  | zero =>
    have hh := harmonic_le_one_add_log M
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      momentTerm, pow_zero, one_mul, pow_one] using hh
  | succ q ih =>
    rw [pow_succ (2 : ℕ), pow_mul]
    exact (moment_step q M).trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => by unfold momentTerm; positivity) ih 2)

private lemma log_power_eventually (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, (1 + Real.log ((N ^ d : ℕ) : ℝ)) ^ k ≤ (N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (by positivity : 0 < (k : ℝ)⁻¹)).const_mul_left
    (2 * (d : ℝ))
  filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually (hsmall.bound (by norm_num : (0 : ℝ) < 1))] with N hlog hbound
  change 1 ≤ Real.log N at hlog
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hl : 1 ≤ (d : ℝ) * Real.log N := one_le_mul_of_one_le_of_one_le hd' hlog
  have hb : 2 * (d : ℝ) * Real.log N ≤ (N : ℝ) ^ (k : ℝ)⁻¹ := by
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity :
      0 ≤ (N : ℝ) ^ (k : ℝ)⁻¹)] using (le_abs_self _).trans hbound
  rw [Nat.cast_pow, Real.log_pow]
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (d : ℝ) * Real.log N)
    (by linarith : 1 + (d : ℝ) * Real.log N ≤ (N : ℝ) ^ (k : ℝ)⁻¹) k).trans_eq ?_
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hk.ne'

/-- A fixed divisor moment on a polynomial range has at most cubic loss. -/
theorem divisor_moment (d q : ℕ) (hd : 0 < d) (hq : 0 < q) :
    ∀ᶠ N : ℕ in atTop,
      (∑ v ∈ Icc 1 (N ^ d), (v.divisors.card : ℝ) ^ q * (v : ℝ)⁻¹) ≤ (N : ℝ) ^ 3 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  filter_upwards [eventually_ge_atTop 1,
    log_power_eventually d (2 ^ r) hd (by positivity)] with N hN hlog
  have h := (moment_le_harmonic r (N ^ d)).trans hlog
  refine (moment_step r (N ^ d)).trans ?_
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold momentTerm; positivity) h 2).trans
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) (by decide : 2 ≤ 3))

end ST.Walk
