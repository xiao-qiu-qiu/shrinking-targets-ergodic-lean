import STVariance

/-! Two colours of separated blocks in a shell. -/

noncomputable section
open Finset Filter
namespace ST

def block (N m j : ℕ) : Finset ℕ := (Ico N (2*N)).filter (fun i => i/m = j)

def paint (N k : ℕ) : Finset ℕ := (range (2*N)).filter (fun j => j%2 = k)

lemma block_sub (N m j : ℕ) : block N m j ⊆ Ico N (2*N) := filter_subset _ _

lemma block_size (N m j : ℕ) (hm : 0 < m) : (block N m j).card ≤ m := by
  have hb : block N m j ⊆ Ico (j*m) (j*m+m) := by
    intro i hi
    have hij := (mem_filter.mp hi).2
    rw [mem_Ico, ← hij, ← Nat.succ_mul]
    exact ⟨Nat.div_mul_le_self i m, (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)⟩
  simpa [Nat.card_Ico] using card_le_card hb

lemma block_sum {R : Type*} [AddCommMonoid R] (N m : ℕ) (f : ℕ → R) :
    (∑ j ∈ range (2*N), ∑ i ∈ block N m j, f i) = ∑ i ∈ Ico N (2*N), f i :=
  sum_fiberwise_of_maps_to (g := fun i => i/m)
    (fun i hi => mem_range.mpr ((Nat.div_le_self i m).trans_lt (mem_Ico.mp hi).2)) f

lemma block_card_sum (N m : ℕ) :
    (∑ j ∈ range (2*N), ((block N m j).card : ℝ)) = N := by
  simpa [Nat.card_Ico, two_mul] using block_sum N m (fun _ => (1:ℝ))

lemma paint_sum {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → R) :
    (∑ k ∈ range 2, ∑ j ∈ paint N k, f j) = ∑ j ∈ range (2*N), f j :=
  sum_fiberwise_of_maps_to (g := fun j => j%2)
    (fun j _ => mem_range.mpr (Nat.mod_lt j (by decide))) f

lemma block_distance {N m k j l i r : ℕ} (hm : 0 < m)
    (hj : j ∈ paint N k) (hl : l ∈ paint N k) (hjl : j < l)
    (hi : i ∈ block N m j) (hr : r ∈ block N m l) : i + m ≤ r := by
  have hjk := (mem_filter.mp hj).2
  have hlk := (mem_filter.mp hl).2
  have he : i / m + 2 ≤ r / m := by
    rw [(mem_filter.mp hi).2, (mem_filter.mp hr).2]
    omega
  have h1 := (Nat.div_lt_iff_lt_mul hm).mp (show i/m < i/m+1 by omega)
  have h2 := (Nat.mul_le_mul_right m he).trans (Nat.div_mul_le_self r m)
  rw [Nat.succ_mul] at h1
  rw [Nat.add_mul, two_mul] at h2
  omega

def width (N : ℕ) (u : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  ∑ i ∈ B, (N:ℝ)^40 * |u i|

def Spaced (N m : ℕ) (u : ℕ → ℝ) (J : Finset ℕ) : Prop :=
  ∀ j ∈ J, ∀ i ∈ block N m j,
    1 + (∑ l ∈ J with l < j, width N u (block N m l)) < |u i|

lemma spaced_eventually {u : ℕ → ℝ} {δ c b : ℝ} (hg : Gaps δ c u) (hb : δ < b) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, (N:ℝ)^b ≤ m → ∀ k, Spaced N m u (paint N k) := by
  filter_upwards [gap_shell_ratio hg.nonneg hg.lt hg.pos hg.positive hg.gap hb 42,
    gap_pow_le hg.nonneg hg.lt hg.pos hg.positive hg.gap 1, eventually_ge_atTop 4]
    with N hgap hp hn
  rw [pow_one] at hp
  have hn4 : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hn' : (0:ℝ) < N := by linarith
  intro m hm k j hj i hi
  have hm' : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  have hi' := block_sub _ _ _ hi
  have hmin := hp.trans (gap_mono hg.pos hg.positive hg.gap (by omega) (mem_Ico.mp hi').1)
  have hui : 0 < u i := hn'.trans_le hmin
  let J := (paint N k).filter (fun l => l < j)
  have hbound (l : ℕ) (hl : l ∈ J) (r : ℕ) (hr : r ∈ block N m l) :
      (N:ℝ)^40 * |u r| ≤ u i / (N:ℝ)^2 := by
    obtain ⟨hl',hlj⟩ := mem_filter.mp hl
    have hri := block_distance hm' hl' hj hlj hr hi
    have hr' := block_sub _ _ _ hr
    have hr1 : 1 ≤ r := by have := (mem_Ico.mp hr').1; omega
    have hri' : (r:ℝ) + m ≤ i := by exact_mod_cast hri
    rw [abs_of_pos (hg.positive r hr1), le_div_iff₀ (by positivity : 0 < (N:ℝ)^2),
      mul_comm _ (u r), mul_assoc, ← pow_add]
    exact hgap r hr' i hi' ((add_le_add le_rfl hm).trans hri')
  have hsum : (∑ l ∈ J, width N u (block N m l)) ≤
      (N:ℝ) * (u i / (N:ℝ)^2) := by
    calc
      _ ≤ ∑ l ∈ J, ((block N m l).card:ℝ) * (u i / (N:ℝ)^2) := by
        refine sum_le_sum fun l hl => (sum_le_sum (hbound l hl)).trans_eq ?_
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ l ∈ range (2*N), ((block N m l).card:ℝ) * (u i / (N:ℝ)^2) :=
        sum_le_sum_of_subset_of_nonneg (fun _ hl => (mem_filter.mp (mem_filter.mp hl).1).1)
          (fun _ _ _ => by positivity)
      _ = _ := by rw [← sum_mul, block_card_sum]
  rw [abs_of_pos hui]
  refine (add_le_add le_rfl hsum).trans_lt ?_
  rw [show (N:ℝ) * (u i / (N:ℝ)^2) = u i / N by field_simp]
  have hq : u i / N ≤ u i / 4 := div_le_div_of_nonneg_left hui.le (by norm_num) hn4
  linarith

end ST
