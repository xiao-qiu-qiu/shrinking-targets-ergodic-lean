import STWeakCut
import STWeakSums

/-! Weak (1,1) maximal inequality for selected dyadic shells on a probability space. -/

open MeasureTheory Finset
noncomputable section
namespace ST
namespace Weak

/-- Exceptional outputs at one scale, outside the ordinary maximal exceptional set. -/
def bad {Z : Type*} (T : Z → Z) (f : Z → ℝ) (X : ℕ → ℝ) (N : ℕ) (t U : ℝ) : Set Z :=
  {z | 4*t*U < ∑ n ∈ Ico N (2*N), X n * f (T^[n] z) ∧
    ¬ (t : EReal) < birkhoffAverageSup T f z}

private lemma flat_factor {a κ U V : ℝ} {N : ℕ} (hN : 0 < N)
    (hU : (N : ℝ) ^ (1-a) = U) (hV : (N : ℝ) ^ (-κ) = V) :
    (N : ℝ) ^ (1-2*a-κ) * N = U ^ 2 * V := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← hU, ← hV, sq, ← Real.rpow_add hpos, ← Real.rpow_add hpos,
    show 1-a+(1-a)+ -κ = 1-2*a-κ+1 by ring, Real.rpow_add hpos, Real.rpow_one]

private lemma rescale {t U W M C B Q V F : ℝ} {N : ℕ} (ht : 0 < t) (hU : 0 < U)
    (hW : W * N = U ^ 2 * V)
    (h : (t*U) ^ 2 * M ≤ 2*C*(U*B*Q + W*(3*t*N*F))) :
    t*M ≤ 2*C*(B*(Q / (t*U)) + 3*V*F) := by
  apply le_of_mul_le_mul_left _ (show 0 < t*U^2 by positivity)
  calc
    _ = (t*U) ^ 2 * M := by ring
    _ ≤ _ := h
    _ = 2*C*(U*B*Q + W*N*(3*t*F)) := by ring
    _ = _ := by rw [hW]; field_simp

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {T : Z → Z} {f : Z → ℝ}

lemma one_scale {a ρ κ C t U V : ℝ} {N : ℕ} (ha : 0 < a) (hr : 1 < ρ) (hc : 0 < C)
    (ht : 0 < t) (hN : 0 < N) (hU : (N : ℝ) ^ (1-a) = U) (hV : (N : ℝ) ^ (-κ) = V)
    (X : ℕ → ℝ) (hx : ∀ n, X n = 0 ∨ X n = 1)
    (hcorr : ∀ h : ℕ, h < N →
      |∑ n ∈ Ico N (2*N-h), (X n - (n : ℝ) ^ (-a)) * (X (n+h) - ((n+h : ℕ) : ℝ) ^ (-a))| ≤
        C * ((N : ℝ) ^ (1-a) * ρ ^ (-(h : ℤ)) + (N : ℝ) ^ (1-2*a-κ)))
    (hcount : (∑ n ∈ Ico N (2*N), X n) ≤ C*(N : ℝ) ^ (1-a))
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (hf0 : ∀ z, 0 ≤ f z) :
    t * μ.real (bad T f X N t U) ≤
      C * (t*U * μ.real {z | t*U < f z}) + 2*C * (geom ρ⁻¹ *
        ((∫ z, cut T f N (t*U) (3*t*N) z ^ 2 ∂μ) / (t*U)) + 3*V*(∫ z, f z ∂μ)) := by
  let g := cut T f N (t*U) (3*t*N)
  let w (n : ℕ) := X n - (n : ℝ) ^ (-a)
  let E := {z | t*U < ∑ n ∈ Ico N (2*N), w n * g (T^[n] z)}
  have hsub : bad T f X N t U ⊆ heavy T f X N (t*U) ∪ E :=
    fun _ hz => shell_split ha ht hN hU hf0 X hx hz.2 hz.1
  have hu : 0 < U := by rw [← hU]; positivity
  have hv : 0 < V := by rw [← hV]; positivity
  have hg : Integrable g μ := cut_integrable hT hf
  have hg0 (z : Z) : 0 ≤ g z := cut_nonneg hf0 z
  have hb (z : Z) : g z ≤ t*U := by
    by_cases h : g z = 0
    · rw [h]
      positivity
    exact (cut_le hf0 z).trans (cut_active h).1
  rw [hU] at hcount
  simp only [hU] at hcorr
  have hE : t * μ.real E ≤ 2*C * (geom ρ⁻¹ * ((∫ z, g z ^ 2 ∂μ) / (t*U)) +
      3*V*(∫ z, f z ∂μ)) := by
    have he := shell_energy hT hg hg0 hb w N (mul_pos ht hu) hu
      (show 0 ≤ (N : ℝ) ^ (1-2*a-κ) by positivity) hc hr (cut_local hf0) hcorr
    refine (rescale ht hu (flat_factor hN hU hV) he).trans ?_
    have hgf : (∫ z, g z ∂μ) ≤ ∫ z, f z ∂μ := integral_mono hg hf (cut_le hf0)
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hgf (by positivity)) _) (by positivity)
  calc
    _ ≤ t * (μ.real (heavy T f X N (t*U)) + μ.real E) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans (measureReal_union_le _ _)) ht.le
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add ?_ hE
      refine (mul_le_mul_of_nonneg_left (heavy_bound hT hf X hx hcount) ht.le).trans ?_
      exact le_of_eq (by ring)

/-- Coefficient of the integral in the estimate away from the ordinary maximal set. -/
def coeff (C ρ q v : ℝ) : ℝ := C * geom q⁻¹ + 2*C * (geom ρ⁻¹ * geom q⁻¹ + 3*geom v)

lemma sum_cost {C ρ t q v : ℝ} (hc : 0 < C) (hr : 1 < ρ) (ht : 0 < t)
    (hq : 1 < q) (hv0 : 0 < v) (hv : v < 1) (hf : Integrable f μ) (hf0 : ∀ z, 0 ≤ f z)
    (g : ℕ → Z → ℝ) (hg : ∀ k, Integrable (g k) μ) (hg0 : ∀ k z, 0 ≤ g k z)
    (hgf : ∀ k z, g k z ≤ f z) (hcut : ∀ k z, g k z ≠ 0 → f z ≤ t * q ^ k)
    (E : ℕ → Set Z)
    (h : ∀ k, t * μ.real (E k) ≤
      C * (t*q^k * μ.real {z | t*q^k < f z}) + 2*C * (geom ρ⁻¹ *
        ((∫ z, g k z ^ 2 ∂μ) / (t*q^k)) + 3*v^k*(∫ z, f z ∂μ))) :
    t * μ.real (⋃ k, E k) ≤ coeff C ρ q v * ∫ z, f z ∂μ := by
  rw [mul_comm t, ← le_div_iff₀ ht]
  apply all_scales
  intro K
  rw [le_div_iff₀ ht, mul_comm _ t]
  have hp := geom_pos (inv_lt_one_of_one_lt₀ hr)
  have hf' : 0 ≤ ∫ z, f z ∂μ := integral_nonneg hf0
  refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le (range K) E) ht.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (s := range K) (fun k _ => h k)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
  calc
    _ ≤ C * (geom q⁻¹ * ∫ z, f z ∂μ) + 2*C * (geom ρ⁻¹ * (geom q⁻¹ * ∫ z, f z ∂μ) +
        3*geom v*(∫ z, f z ∂μ)) := by
      have h1 := large_sum hf hf0 t hq K
      have h2 := small_sum hf hf0 ht hq K g hg hg0 hgf hcut
      have h3 := geom_bound hv0.le hv K
      gcongr
    _ = _ := by unfold coeff; ring

end Weak
open Weak

/-- Dyadic shell weak (1,1) bound. The constant is independent of the system and its observable. -/
theorem shell_weak {a ρ κ C : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : 1 < ρ)
    (hk : 0 < κ) (hc : 0 < C) (X : ℕ → ℝ) (hx : ∀ n, X n = 0 ∨ X n = 1)
    (hcorr : ∀ k h : ℕ, let N : ℕ := 2^k; h < N →
      |∑ n ∈ Finset.Ico N (2*N-h), (X n - (n : ℝ)^(-a)) * (X (n+h) - ((n+h : ℕ) : ℝ)^(-a))| ≤
        C * ((N : ℝ)^(1-a) * ρ^(-(h : ℤ)) + (N : ℝ)^(1-2*a-κ)))
    (hcount : ∀ k : ℕ, let N : ℕ := 2^k; (∑ n ∈ Finset.Ico N (2*N), X n) ≤ C*(N : ℝ)^(1-a)) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
      [IsProbabilityMeasure μ] (T : Z → Z), MeasurePreserving T μ μ →
      ∀ f : Z → ℝ, Integrable f μ → (∀ z, 0 ≤ f z) → ∀ «λ'» : ℝ, 0 < «λ'» →
      μ.real {z | ∃ k : ℕ, let N : ℕ := 2^k; «λ'»*(N : ℝ)^(1-a) <
        ∑ n ∈ Finset.Ico N (2*N), X n * f (T^[n] z)} ≤ D * (∫ z, f z ∂μ) / «λ'» := by
  let q := (2 : ℝ) ^ (1-a)
  let v := (2 : ℝ) ^ (-κ)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (sub_pos.mpr ha1)
  have hv0 : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
  have hv : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hk)
  refine ⟨4*(1 + coeff C ρ q v), ?_, ?_⟩
  · have h1 := geom_pos (inv_lt_one_of_one_lt₀ hq)
    have h2 := geom_pos (inv_lt_one_of_one_lt₀ hr)
    have h3 := geom_pos hv
    unfold coeff
    positivity
  intro Z _ μ _ T hT f hf hf0 level hlevel
  let t := level / 4
  have ht : 0 < t := div_pos hlevel (by norm_num)
  let E (k : ℕ) := bad T f X (2^k) t (q^k)
  let g (k : ℕ) := cut T f (2^k) (t*q^k) (3*t*((2^k : ℕ) : ℝ))
  have he : t * μ.real (⋃ k, E k) ≤ coeff C ρ q v * ∫ z, f z ∂μ := by
    refine sum_cost hc hr ht hq hv0 hv hf hf0 g (fun _ => cut_integrable hT hf)
      (fun _ => cut_nonneg hf0) (fun _ => cut_le hf0) (fun _ _ h => (cut_active h).1) E ?_
    intro k
    exact one_scale ha hr hc ht (by positivity : 0 < (2^k : ℕ)) (dyadic_pow k (1-a))
      (dyadic_pow k (-κ)) X hx (hcorr k) (hcount k) hT hf hf0
  let H := {z | (t : EReal) < birkhoffAverageSup T f z}
  have hh : t * μ.real H ≤ ∫ z, f z ∂μ := maximal_bound hT hf hf0 ht
  have hbound : μ.real (H ∪ ⋃ k, E k) ≤ 4*(1 + coeff C ρ q v) * (∫ z, f z ∂μ) / level := by
    refine (measureReal_union_le _ _).trans ?_
    rw [le_div_iff₀ hlevel]
    dsimp only [t] at hh he
    linarith only [hh, he]
  refine (measureReal_mono ?_).trans hbound
  rintro z ⟨k, hz⟩
  by_cases h : (t : EReal) < birkhoffAverageSup T f z
  · exact Or.inl h
  refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_, h⟩)
  change 4*t*q^k < _
  rw [show 4*t = level by unfold t; ring]
  change level * ((2^k : ℕ) : ℝ)^(1-a) < _ at hz
  rw [dyadic_pow] at hz
  exact hz

end ST
