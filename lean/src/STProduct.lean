import STProbe
import STBlocks

/-! The expectation of a product of affine functions of block sums
factorizes: the last block cannot cancel any previous frequency.
This uses one frequency per block, without any independence hypothesis
on the individual hits. -/

noncomputable section
open Finset MeasureTheory
namespace ST

variable {N m : ℕ} {u : ℕ → ℝ} {S : ℕ → Set Tor} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def batch (N m : ℕ) (u : ℕ → ℝ) (S : ℕ → Set Tor) (w : ℕ → ℝ)
    (J : Finset ℕ) (y : ℝ) : ℝ :=
  ∏ j ∈ J, factor N u S w (block N m j) y

lemma batch_insert {J : Finset ℕ} {j : ℕ} (hj : j ∉ J) (w : ℕ → ℝ) :
    batch N m u S w (insert j J) =
      fun y => batch N m u S w J y * factor N u S w (block N m j) y := by
  funext y
  exact (prod_insert hj).trans (mul_comm _ _)

lemma int_batch (hn : 0 < N) (u : ℕ → ℝ) (S : ℕ → Set Tor) (w : ℕ → ℝ) (J : Finset ℕ) :
    Integrable (batch N m u S w J) ν := by
  induction J using Finset.induction_on with
  | empty =>
    unfold batch
    simp only [prod_empty]
    exact integrable_const _
  | @insert j J hj ih =>
    rw [batch_insert hj]
    exact int_factor_mul hn ih _ _ _ _

private lemma probe_batch (hn : 0 < N) (u : ℕ → ℝ) (S : ℕ → Set Tor)
    (hf : ∀ t : ℝ, 1 < |t| → (∫ y, e (t*y) ∂ν) = 0) (w : ℕ → ℝ) (J : Finset ℕ) :
    ∀ t : ℝ, 1 + (∑ j ∈ J, width N u (block N m j)) < |t| →
      probe ν (batch N m u S w J) t = 0 := by
  induction J using Finset.induction_on with
  | empty =>
    intro t ht
    simpa only [probe, batch, prod_empty, Complex.ofReal_one, one_mul] using
      hf t (by simpa only [sum_empty, add_zero] using ht)
  | @insert j J hj ih =>
    intro t ht
    rw [sum_insert hj] at ht
    have hw : 0 ≤ width N u (block N m j) := sum_nonneg fun _ _ => by positivity
    have hq : 1 + (∑ l ∈ J, width N u (block N m l)) < |t| := by linarith
    rw [batch_insert hj, probe_step hn (int_batch hn _ _ _ _) u S w _ t, ih t hq, zero_mul]
    intro i hi v _ hv
    apply ih
    have hv' : |v| ≤ width N u (block N m j) :=
      hv.trans (single_le_sum (f := fun i => (N:ℝ)^40 * |u i|) (fun _ _ => by positivity) hi)
    have htri : |t| ≤ |t+v| + |v| := by
      simpa only [add_sub_cancel_right] using abs_sub (t+v) v
    linarith

private lemma spaced_sub {J K : Finset ℕ} (h : Spaced N m u K) (hsub : J ⊆ K) :
    Spaced N m u J := by
  intro j hj i hi
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) (h j (hsub hj) i hi)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
    (fun _ _ _ => sum_nonneg fun _ _ => by positivity)

theorem batch_mean (hn : 0 < N) (S : ℕ → Set Tor)
    (hf : ∀ t : ℝ, 1 < |t| → (∫ y, e (t*y) ∂ν) = 0)
    (w : ℕ → ℝ) {J : Finset ℕ} (hsep : Spaced N m u J) :
    (∫ y, batch N m u S w J y ∂ν) =
      ∏ j ∈ J, (1 + ∑ i ∈ block N m j, w i * volume.real (S i)) := by
  induction J using Finset.induction_on_max with
  | empty => simp [batch]
  | insert j J hj ih =>
    have hj' : j ∉ J := fun h => lt_irrefl j (hj j h)
    have hJ : J ⊆ insert j J := subset_insert _ _
    have hz (i : ℕ) (hi : i ∈ block N m j) (v : ℝ) (hv : |u i| ≤ |v|)
        (_ : |v| ≤ (N:ℝ)^40 * |u i|) : probe ν (batch N m u S w J) (0+v) = 0 := by
      rw [zero_add]
      apply probe_batch hn _ _ hf
      have h := hsep j (mem_insert_self _ _) i hi
      rw [filter_insert, ite_eq_right (lt_irrefl j), filter_true_of_mem hj] at h
      exact h.trans_le hv
    have he := probe_step hn (int_batch (ν := ν) (m := m) hn u S w J) u S w (block N m j) 0 hz
    rw [probe_zero, probe_zero, ← Complex.ofReal_mul, Complex.ofReal_inj] at he
    rw [batch_insert hj', he, ih (spaced_sub hsep hJ), prod_insert hj', mul_comm]

end ST
