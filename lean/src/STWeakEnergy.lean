import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The L² estimate for a single shell. Only forward iterates are used. -/

open MeasureTheory Finset
noncomputable section
namespace ST.Weak

/-- Uniform bound for the partial geometric sums with ratio `r ∈ [0,1)`. -/
def geom (r : ℝ) := 1 / (1 - r)

lemma geom_pos {r : ℝ} (hr : r < 1) : 0 < geom r :=
  div_pos one_pos (sub_pos.mpr hr)

lemma geom_bound {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) (N : ℕ) :
    ∑ i ∈ range N, r ^ i ≤ geom r := by
  apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
  linarith only [geom_sum_mul r N, pow_nonneg h0 N]

/-- Reindex the upper triangle by displacement, including the diagonal. -/
private lemma triangle (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ Ico N (2*N), ∑ j ∈ Ico N (2*N), if i ≤ j then F i j else 0) =
      ∑ h ∈ range N, ∑ i ∈ Ico N (2*N-h), F i (i+h) := by
  let s := Ico N (2*N)
  have e := sum_product s s (fun p : ℕ × ℕ => if p.1 ≤ p.2 then F p.1 p.2 else 0)
  rw [← e, ← sum_filter (fun p : ℕ × ℕ => p.1 ≤ p.2) (fun p => F p.1 p.2),
    sum_sigma' (range N) (fun h => Ico N (2*N-h)) (fun h i => F i (i+h))]
  refine sum_bij' (fun p _ => ⟨p.2 - p.1, p.1⟩) (fun q _ => (q.2, q.2 + q.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [s, mem_filter, mem_product, mem_Ico, mem_sigma, mem_range] at hp ⊢
    omega
  · rintro ⟨h,i⟩ hp
    simp only [s, mem_filter, mem_product, mem_Ico, mem_sigma, mem_range] at hp ⊢
    omega
  · rintro ⟨i,j⟩ hp
    exact Prod.ext rfl (Nat.add_sub_of_le (mem_filter.mp hp).2)
  · rintro ⟨h,i⟩ _
    simp
  · rintro ⟨i,j⟩ hp
    exact congrArg (F i) (Nat.add_sub_of_le (mem_filter.mp hp).2).symm

/-- Count both triangles, using nonnegativity to count the diagonal twice. -/
private lemma double_triangle (N : ℕ) (F : ℕ → ℕ → ℝ)
    (hs : ∀ i j, F i j = F j i) (hd : ∀ i, 0 ≤ F i i) :
    (∑ i ∈ Ico N (2*N), ∑ j ∈ Ico N (2*N), F i j) ≤
      2 * ∑ h ∈ range N, ∑ i ∈ Ico N (2*N-h), F i (i+h) := by
  let s := Ico N (2*N)
  let H (i j : ℕ) := if i ≤ j then F i j else 0
  rw [← triangle, two_mul (_ : ℝ)]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (H i j + H j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with h | rfl | h
      · simp [H, h.le, not_le.mpr h]
      · simpa [H] using hd i
      · simp [H, h.le, not_le.mpr h, hs i j]
    _ = _ := by
      simp only [sum_add_distrib]
      exact congrArg ((∑ i ∈ s, ∑ j ∈ s, H i j) + ·)
        (sum_comm (s := s) (t := s) (f := fun i j => H j i))

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {T : Z → Z}
    {g : Z → ℝ} {b : ℝ}

lemma mul_int (hg : Integrable g μ) (hg0 : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ b)
    (hT : MeasurePreserving T μ μ) (i j : ℕ) :
    Integrable (fun z => g (T^[i] z) * g (T^[j] z)) μ := by
  refine ((hT.iterate i).integrable_comp_of_integrable hg).mul_bdd
    ((hT.iterate j).integrable_comp_of_integrable hg).aestronglyMeasurable
    (c := b) (ae_of_all _ fun z => ?_)
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hg0 _)] using hb (T^[j] z)

lemma sq_int (hg : Integrable g μ) (hg0 : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ b) :
    Integrable (fun z => g z ^ 2) μ := by
  simp only [sq]
  exact hg.mul_bdd hg.aestronglyMeasurable (c := b) (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 z)]
    exact hb z)

private lemma shift_int (hT : MeasurePreserving T μ μ) {u : Z → ℝ} (hu : Integrable u μ) :
    ∫ z, u (T z) ∂μ = ∫ z, u z ∂μ := by
  rw [← integral_map hT.aemeasurable (hT.map_eq.symm ▸ hu.aestronglyMeasurable), hT.map_eq]

/-- Unnormalized forward correlation of the input. -/
def lag (μ : Measure Z) (T : Z → Z) (g : Z → ℝ) (h : ℕ) : ℝ :=
  ∫ z, g z * g (T^[h] z) ∂μ

lemma lag_nonneg (μ : Measure Z) (T : Z → Z) (hg0 : ∀ z, 0 ≤ g z) (h : ℕ) :
    0 ≤ lag μ T g h := integral_nonneg fun _ => mul_nonneg (hg0 _) (hg0 _)

lemma lag_le (hT : MeasurePreserving T μ μ) (hg : Integrable g μ)
    (hg0 : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ b) (h : ℕ) :
    lag μ T g h ≤ ∫ z, g z ^ 2 ∂μ := by
  have hsq := sq_int hg hg0 hb
  have hsq' : Integrable (fun z => g (T^[h] z) ^ 2) μ :=
    (hT.iterate h).integrable_comp_of_integrable hsq
  have hmul : Integrable (fun z => g z * g (T^[h] z)) μ := mul_int hg hg0 hb hT 0 h
  calc
    _ ≤ ∫ z, (g z ^ 2 + g (T^[h] z) ^ 2) / 2 ∂μ := by
      refine integral_mono hmul ((hsq.add hsq').div_const 2) fun z => ?_
      change g z * g (T^[h] z) ≤ (g z ^ 2 + g (T^[h] z) ^ 2) / 2
      linarith only [sq_nonneg (g z - g (T^[h] z))]
    _ = _ := by
      rw [integral_div, integral_add hsq hsq', shift_int (hT.iterate h) hsq]
      ring

/-- The total correlation is controlled by a forward local mass bound on the support of `g`. -/
lemma lag_sum (hT : MeasurePreserving T μ μ) (hg : Integrable g μ)
    (hg0 : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ b) {N : ℕ} {L : ℝ}
    (hlocal : ∀ z, g z ≠ 0 → ∑ h ∈ range N, g (T^[h] z) ≤ L) :
    ∑ h ∈ range N, lag μ T g h ≤ L * ∫ z, g z ∂μ := by
  have hi (h : ℕ) (_ : h ∈ range N) : Integrable (fun z => g z * g (T^[h] z)) μ :=
    mul_int hg hg0 hb hT 0 h
  unfold lag
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hi) (hg.const_mul L) fun z => ?_
  change (∑ h ∈ range N, g z * g (T^[h] z)) ≤ L * g z
  rw [← mul_sum, mul_comm L]
  by_cases hz : g z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (hlocal z hz) (hg0 z)

/-- Chebyshev's inequality followed by the stationary correlation expansion. -/
lemma shell_lag_bound [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Integrable g μ) (hg0 : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ b)
    (w : ℕ → ℝ) (N : ℕ) {d : ℝ} (hd : 0 < d) :
    d ^ 2 * μ.real {z | d < ∑ n ∈ Ico N (2*N), w n * g (T^[n] z)} ≤
      2 * ∑ h ∈ range N, (∑ i ∈ Ico N (2*N-h), w i * w (i+h)) * lag μ T g h := by
  let s := Ico N (2*N)
  let A (i : ℕ) (z : Z) := w i * g (T^[i] z)
  let B (i j : ℕ) (z : Z) := A i z * A j z
  let F (i j : ℕ) := ∫ z, B i j z ∂μ
  have factor (i j : ℕ) :
      B i j = fun z => w i * w j * (g (T^[i] z) * g (T^[j] z)) := by
    funext z
    exact mul_mul_mul_comm _ _ _ _
  have hi (i j : ℕ) : Integrable (B i j) μ := by
    rw [factor]
    exact (mul_int hg hg0 hb hT i j).const_mul _
  have hi' (i : ℕ) (_ : i ∈ s) : Integrable (fun z => ∑ j ∈ s, B i j z) μ :=
    integrable_finsetSum s fun j _ => hi i j
  have expan (z : Z) : (∑ i ∈ s, A i z) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, B i j z := by
    rw [sq, sum_mul]
    simp only [mul_sum, B]
  have hint : Integrable (fun z => (∑ i ∈ s, A i z) ^ 2) μ := by
    simp_rw [expan]
    exact integrable_finsetSum s hi'
  have hs (i j : ℕ) : F i j = F j i := by
    unfold F B
    simp_rw [mul_comm (A i _)]
  have hp (i : ℕ) : 0 ≤ F i i := integral_nonneg fun z => mul_self_nonneg (A i z)
  have hshift (i h : ℕ) : F i (i+h) = w i * w (i+h) * lag μ T g h := by
    have hu : Integrable (fun z => g z * g (T^[h] z)) μ := mul_int hg hg0 hb hT 0 h
    unfold F lag
    rw [factor, integral_const_mul, ← shift_int (hT.iterate i) hu]
    simp only [← Function.iterate_add_apply, add_comm h i]
  calc
    _ ≤ d ^ 2 * μ.real {z | d ^ 2 ≤ (∑ i ∈ s, A i z) ^ 2} := by
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg d)
      exact fun _ hz => pow_le_pow_left₀ hd.le (le_of_lt hz) 2
    _ ≤ ∫ z, (∑ i ∈ s, A i z) ^ 2 ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint _
    _ = ∑ i ∈ s, ∑ j ∈ s, F i j := by
      simp_rw [expan]
      rw [integral_finsetSum s hi']
      exact sum_congr rfl fun i _ => integral_finsetSum s fun j _ => hi i j
    _ ≤ 2 * ∑ h ∈ range N, ∑ i ∈ Ico N (2*N-h), F i (i+h) :=
      double_triangle N F hs hp
    _ = _ := by simp only [hshift, sum_mul]

/-- The summable part of the kernel costs one square norm. The flat part
costs only the local mass times one first moment. -/
lemma shell_energy [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Integrable g μ) (hg0 : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ b)
    (w : ℕ → ℝ) (N : ℕ) {d L U W C r : ℝ} (hd : 0 < d)
    (hU : 0 < U) (hW : 0 ≤ W) (hc : 0 < C) (hr : 1 < r)
    (hlocal : ∀ z, g z ≠ 0 → ∑ h ∈ range N, g (T^[h] z) ≤ L)
    (hcorr : ∀ h : ℕ, h < N →
      |∑ n ∈ Ico N (2*N-h), w n * w (n+h)| ≤ C * (U * r ^ (-(h : ℤ)) + W)) :
    d ^ 2 * μ.real {z | d < ∑ n ∈ Ico N (2*N), w n * g (T^[n] z)} ≤
      2 * C * (U * geom r⁻¹ * (∫ z, g z ^ 2 ∂μ) + W * (L * ∫ z, g z ∂μ)) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  let Q := ∫ z, g z ^ 2 ∂μ
  have hQ : 0 ≤ Q := integral_nonneg fun z => sq_nonneg _
  refine (shell_lag_bound hT hg hg0 hb w N hd).trans ?_
  calc
    _ ≤ 2 * ∑ h ∈ range N, C * (U * r⁻¹ ^ h * Q + W * lag μ T g h) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => ?_) (by norm_num)
      have h1 := (le_abs_self _).trans (hcorr h (mem_range.mp hh))
      rw [zpow_neg, zpow_natCast, ← inv_pow] at h1
      refine (mul_le_mul_of_nonneg_right h1 (lag_nonneg μ T hg0 h)).trans ?_
      rw [mul_assoc, add_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (lag_le hT hg hg0 hb h)
          (by positivity)) _) hc.le
    _ = 2 * C * (U * (∑ h ∈ range N, r⁻¹ ^ h) * Q + W * ∑ h ∈ range N, lag μ T g h) := by
      rw [← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, ← mul_assoc 2 C]
    _ ≤ _ := by
      have h1 := geom_bound (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr) N
      have h2 := lag_sum hT hg hg0 hb hlocal
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hU.le) hQ)
        (mul_le_mul_of_nonneg_left h2 hW)) (by positivity)

end ST.Weak
