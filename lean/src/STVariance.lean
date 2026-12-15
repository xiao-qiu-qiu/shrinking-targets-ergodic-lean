import STBoundary
import STSpectral
import STGap

/-! Uniform square estimates for every subset of a shell. -/

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical
namespace ST

structure Targets (a : ℝ) (L : ℕ) (S : ℕ → Set Tor) : Prop where
  size : ∀ n, 1 ≤ n → volume.real (S n) = (n:ℝ)^(-a)
  cuts : ∀ n, 1 ≤ n → ∃ E : Finset Tor, E.card ≤ L ∧ Cuts (S n) E

structure Gaps (δ c : ℝ) (u : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ δ
  lt : δ < 1
  pos : 0 < c
  positive : ∀ n, 1 ≤ n → 0 < u n
  gap : ∀ n : ℕ, 1 ≤ n → 1 + c * (n:ℝ)^(-δ) ≤ u (n+1) / u n

def Decay (a δ : ℝ) (ν : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, ‖∫ y, (Real.fourierChar (-(t*y)) : ℂ) ∂ν‖ ≤
    C * (Real.log (2 + |t|)) ^ (-((1+a)/(1-δ)))

def hit (u : ℕ → ℝ) (S : ℕ → Set Tor) (n : ℕ) (y : ℝ) : ℝ :=
  bit (S n) (point (u n) y)

def sm (N : ℕ) (u : ℕ → ℝ) (S : ℕ → Set Tor) (n : ℕ) (y : ℝ) : ℝ :=
  smooth (N^40) (S n) (point (u n) y)

variable {a δ c : ℝ} {u : ℕ → ℝ} {L : ℕ} {S : ℕ → Set Tor}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem targets_of_intervals (a : ℝ) (L : ℕ) (I : ℕ → Set ℝ)
    (hI : ∀ n, 1 ≤ n → I n ⊆ Set.Ico 0 1 ∧ volume.real (I n) = (n:ℝ)^(-a) ∧
      ∃ F : Finset (Set ℝ), F.card ≤ L ∧ (∀ J ∈ F, Set.OrdConnected J) ∧ I n = ⋃ J ∈ F, J) :
    Targets a (2*L+1) (fun n => repr01 ⁻¹' I n) := by
  have h (n : ℕ) (hn : 1 ≤ n) : MeasurableSet (I n) ∧
      ∃ E : Finset Tor, E.card ≤ 2*L+1 ∧ Cuts (repr01 ⁻¹' I n) E := by
    obtain ⟨hs, -, F, hF, hJ, he⟩ := hI n hn
    obtain ⟨hm, E, hE, hc⟩ := cuts_of_intervals _ F hJ he hs
    exact ⟨hm, E, by omega, hc⟩
  exact ⟨fun n hn => (volume_repr01 (h n hn).1 (hI n hn).1).trans (hI n hn).2.1,
    fun n hn => (h n hn).2⟩

lemma hit_repr (u : ℕ → ℝ) (I : ℕ → Set ℝ) (n : ℕ) (y : ℝ) :
    hit u (fun n => repr01 ⁻¹' I n) n y =
      (I n).indicator (fun _ => (1:ℝ)) (Int.fract (u n*y)) := by
  simp [hit, bit, point, Set.indicator]

lemma Targets.measurable (hs : Targets a L S) {n : ℕ} (hn : 1 ≤ n) : MeasurableSet (S n) := by
  obtain ⟨_, _, hc⟩ := hs.cuts n hn
  exact hc.measurable

lemma Targets.amp_le (hs : Targets a L S) {N i h : ℕ} (hi : 1 ≤ i)
    (hh : h ∈ Icc 1 (N^40)) :
    ‖amp (N^40) (S i) h‖ ≤ (i:ℝ)^(-a) ∧ ‖amp (N^40) (S i) h‖ ≤ (L:ℝ)/h := by
  obtain ⟨E,hE,hc⟩ := hs.cuts i hi
  have h1 : ‖amp (N^40) (S i) h‖ ≤ ‖coeff (S i) h‖ := by
    rw [amp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_mem hh).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_mem hh).2
  exact ⟨h1.trans ((coeff_vol _ _).trans_eq (hs.size i hi)),
    h1.trans ((coeff_decay hc (mem_Icc.mp hh).1).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hE) (by positivity)))⟩

lemma shell_card {N : ℕ} {B : Finset ℕ} (hb : B ⊆ Ico N (2*N)) : B.card ≤ N := by
  have h := card_le_card hb
  rw [Nat.card_Ico] at h
  omega

lemma eventually_power {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N:ℝ)^ε :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

theorem smooth_variance (ha : 0 < a) (ha1 : a < 1) (hg : Gaps δ c u)
    (hs : Targets a L S) (hd : Decay a δ ν) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Ico N (2*N) →
      (∫ y, (∑ i ∈ B, (sm N u S i y - (i:ℝ)^(-a)))^2 ∂ν) ≤ B.card * (N:ℝ)^(-a+ε) := by
  obtain ⟨A, hspec⟩ := spectral_bound a L (ε/2) (by positivity)
  filter_upwards [hspec, gap_fourier_threshold hg.nonneg hg.lt hg.pos hg.positive hg.gap
    ha ha1 hd A (ε := ε/2/4) (by positivity), eventually_ge_atTop 1,
    eventually_power (half_pos he) 4] with N hsp hgap hn h4
  intro B hb
  obtain ⟨T,hT,hu,hsep,hdec⟩ := hgap
  let b i := amp (N^40) (S i)
  let V (y : ℝ) := ∑ i ∈ B, ∑ h ∈ Icc 1 (N^40), b i h * e ((h:ℝ)*(u i*y))
  have hV : (∫ y, ‖V y‖^2 ∂ν) ≤ B.card * (N:ℝ)^(-a+ε/2) := by
    refine hsp B u T ν b (shell_card hb) hT (fun i hi => hu i (hb hi))
      (fun i hi j hj => hsep i (hb hi) j (hb hj)) hdec ?_
    intro i hi h hh
    have hNi := (mem_Ico.mp (hb hi)).1
    obtain ⟨hvol,hamp⟩ := hs.amp_le (hn.trans hNi) hh
    exact ⟨hvol.trans (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hNi)
      (by linarith)), hamp⟩
  have hH : 0 < N^40 := by positivity
  have heq (y : ℝ) : (∑ i ∈ B, (sm N u S i y - (i:ℝ)^(-a))) = 2*(V y).re := by
    unfold V
    rw [Complex.re_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sm, ← hs.size i (hn.trans (mem_Ico.mp (hb hi)).1), smooth_expansion hH]
    simp only [b, point, wave_coe]
  simp_rw [heq, mul_pow]
  rw [integral_const_mul]
  have hle : (∫ y, (V y).re^2 ∂ν) ≤ ∫ y, ‖V y‖^2 ∂ν := by
    have hcont : Continuous V := by unfold V; fun_prop
    have h : Integrable (fun y => ‖V y‖^2) ν := by
      let C := ∑ i ∈ B, ∑ k ∈ Icc 1 (N^40), ‖b i k‖
      refine int_small (c := C^2) (by fun_prop) fun y => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
      exact sum_le_sum fun i _ => (norm_sum_le _ _).trans (by simp)
    have hbound (y : ℝ) : (V y).re ^ 2 ≤ ‖V y‖ ^ 2 :=
      sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))
    exact integral_mono (h.mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound y)) h hbound
  refine (mul_le_mul_of_nonneg_left (hle.trans hV) (by positivity : (0:ℝ) ≤ 2^2)).trans ?_
  have hn' : (0:ℝ) < N := by positivity
  rw [show -a+ε = ε/2 + (-a+ε/2) by ring, Real.rpow_add hn' (ε/2) (-a+ε/2),
    mul_left_comm (B.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (by norm_num; exact h4) (by positivity)

lemma smoothing_L1 (ha : 0 < a) (ha1 : a < 1) (hg : Gaps δ c u)
    (hs : Targets a L S) (hd : Decay a δ ν) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ Ico N (2*N),
      (∫ y, |hit u S i y - sm N u S i y| ∂ν) ≤ (N:ℝ)^(-1-a+ε) := by
  filter_upwards [gap_fourier_threshold hg.nonneg hg.lt hg.pos hg.positive hg.gap
    ha ha1 hd 1 (half_pos he), eventually_ge_atTop 2,
    eventually_power (half_pos he) (1+12*(L:ℝ))] with N hgap hn hL
  intro i hi
  obtain ⟨T,hT,hmin,_,hdec⟩ := hgap
  obtain ⟨E,hE,hc⟩ := hs.cuts i (by have := mem_Ico.mp hi; omega)
  have hn2 : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hn' : (0:ℝ) < N := by linarith
  have hq : 1 / (N:ℝ)^8 ≤ (N:ℝ)^(-1-a+ε/2) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hf (h : ℕ) (hh : 0 < h) : ‖∫ y, e ((h:ℝ) * u i * y) ∂ν‖ ≤ (N:ℝ)^(-1-a+ε/2) := by
    apply hdec
    have h1 : T < u i := (lt_mul_of_one_lt_right hT
      (show (1:ℝ) < (N:ℝ)^1 by rw [pow_one]; linarith)).trans_le (hmin i hi)
    exact h1.trans_le ((le_mul_of_one_le_left (hT.trans h1).le (by exact_mod_cast hh)).trans
      (le_abs_self _))
  refine (smooth_error_L1 hn hq hc hf).trans ?_
  rw [show -1-a+ε = ε/2+(-1-a+ε/2) by ring, Real.rpow_add hn' (ε/2) (-1-a+ε/2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (by gcongr) hL

end ST
