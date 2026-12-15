import STPacketTrial

/-! Integer dilations for a divisor packet and the resulting trial for a whole cell. -/

noncomputable section
open Finset
open scoped Classical

namespace ST.Packet

private lemma digit_hit {M L D d k : ℕ} {X x : ℝ} (hX : 1 ≤ X)
    (hsize : X ≤ (D : ℝ) * M) (hd : M < d) (hdL : d ∣ L) (hdk : d ∣ k)
    (hx : Slice (L * D) (D * k) x) : Int.fract (((L / d : ℕ) : ℝ) * x) < 1 / X := by
  let z := ((L / d : ℕ) : ℝ) * x - ((k / d : ℕ) : ℝ)
  have hl : (d : ℝ) * ((L / d : ℕ) : ℝ) = L := by exact_mod_cast Nat.mul_div_cancel' hdL
  have hk : (d : ℝ) * ((k / d : ℕ) : ℝ) = k := by exact_mod_cast Nat.mul_div_cancel' hdk
  have he : (D : ℝ) * d * z = ((L * D : ℕ) : ℝ) * x - ((D * k : ℕ) : ℝ) := by
    unfold z
    push_cast
    rw [mul_assoc, mul_sub, ← mul_assoc (d : ℝ), hl, hk]
    ring
  have hXd := hsize.trans (mul_le_mul_of_nonneg_left
    (show (M : ℝ) ≤ d by exact_mod_cast hd.le) (Nat.cast_nonneg D))
  have hX0 : 0 < X := by linarith
  have hz : 0 ≤ z := nonneg_of_mul_nonneg_right
    (he.symm ▸ sub_nonneg.mpr hx.1) (hX0.trans_le hXd)
  have hz' : z < 1 / X := by
    rw [lt_div_iff₀ hX0, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hXd hz) (by rw [he]; linarith only [hx.2])
  have hz1 : z < 1 := hz'.trans_le (div_le_self (by norm_num) hX)
  have hfract := Int.fract_eq_self.mpr ⟨hz, hz1⟩
  change Int.fract (_ - ((k / d : ℕ) : ℝ)) = z at hfract
  rw [Int.fract_sub_natCast] at hfract
  exact hfract ▸ hz'

private lemma packet_gap {M L d e : ℕ} (hd : d ≤ 2*M) (he : e + 1 = d)
    (hdL : d ∣ L) (heL : e ∣ L) (he0 : 0 < e) :
    (2*M+1) * (L / d) ≤ 2*M * (L / e) := by
  apply Nat.le_of_mul_le_mul_left _ he0
  calc
    _ = (2*M*e + e) * (L / d) := by ring
    _ ≤ (2*M*d) * (L / d) :=
      Nat.mul_le_mul_right _ (by rw [← he, Nat.mul_add, Nat.mul_one]; omega)
    _ = _ := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel' hdL, Nat.mul_left_comm e, Nat.mul_div_cancel' heL]

def packet {M L D : ℕ} (s : ℕ) {X : ℝ} (hL : 0 < L)
    (hdiv : ∀ d ∈ Ioc M (2*M), d ∣ L) (hD : 2 ≤ D) (hX : 1 ≤ X)
    (hsize : X ≤ (D : ℝ) * M) : Trial M s M (1 / X) where
  b := L * D
  pos := Nat.mul_pos hL (by omega)
  v r := L / (2*M-r)
  vpos r hr := by
    have hd := hdiv (2*M-r) (mem_Ioc.mpr (by omega))
    exact Nat.div_pos (Nat.le_of_dvd hL hd) (by omega)
  bound r _ := by
    rw [Nat.mul_comm L]
    exact Nat.mul_le_mul hD (Nat.div_le_self _ _)
  gap r hr := packet_gap (by omega) (by omega)
    (hdiv _ (mem_Ioc.mpr (by omega))) (hdiv _ (mem_Ioc.mpr (by omega))) (by omega)
  win j := j ∈ (bin M L s).image (D * ·)
  hits j _ hw x hx := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
    have hk' := (mem_filter.mp hk).2.1
    refine hk'.trans (card_le_card_of_injOn (fun d => 2*M-d) ?_ ?_)
    · intro d hd
      obtain ⟨hd, hdk⟩ := mem_filter.mp hd
      obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hd
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), ?_⟩
      simp only [Nat.sub_sub_self h₂]
      exact digit_hit hX hsize h₁ (hdiv d hd) hdk hx
    · intro d hd e he h
      have hd' := (mem_Ioc.mp (mem_filter.mp hd).1).2
      have he' := (mem_Ioc.mp (mem_filter.mp he).1).2
      dsimp at h
      omega

lemma packet_prob {M L D : ℕ} (s : ℕ) {X : ℝ} (hL : 0 < L)
    (hdiv : ∀ d ∈ Ioc M (2*M), d ∣ L) (hD : 2 ≤ D) (hX : 1 ≤ X)
    (hsize : X ≤ (D : ℝ) * M) :
    (packet s hL hdiv hD hX hsize).prob = (bin M L s).card / ((L : ℝ) * D) := by
  have hD0 : 0 < D := by omega
  let W := (bin M L s).image (D * ·)
  have hsub : W ⊆ range (L * D) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    rw [mem_range, Nat.mul_comm L]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hk).1) hD0
  have hfilter : (range (L * D)).filter (· ∈ W) = W := by
    ext j
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hsub h))
  have hc : W.card = (bin M L s).card :=
    card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hD0 h)
  change (∑ j ∈ range (L * D), bit (j ∈ W)) / ((L * D : ℕ) : ℝ) = _
  have hb (j : ℕ) : bit (j ∈ W) = if j ∈ W then 1 else 0 := by
    by_cases h : j ∈ W <;> simp [bit, h]
  simp_rw [hb]
  rw [sum_boole, hfilter, hc, Nat.cast_mul]

/-- Take the mixed-radix resolution `D = ⌈X/M⌉`. A single winning subinterval per
residue suffices, and the packet length divides the common cell width exactly. -/
theorem cell_trial {M L B : ℕ} (s : ℕ) {X : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hdiv : ∀ d ∈ Ioc M (2*M), d ∣ L) (hB : 0 < B) (hMB : M ∣ B)
    (hX : 2 * (B : ℝ) ≤ X) :
    ∃ p : Trial M s B (1/X), (B : ℝ) * beta M L s / (4 * X * 2^s) ≤ p.prob := by
  let D := ⌈X / M⌉₊
  let r := B / M
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hB hMB) hM
  have hrM : r * M = B := Nat.div_mul_cancel hMB
  have hrM' : (r : ℝ) * M = B := by exact_mod_cast hrM
  have hMB' : (M : ℝ) ≤ B := by exact_mod_cast Nat.le_of_dvd hB hMB
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hsize : X ≤ (D : ℝ) * M := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hD : 2 ≤ D := by
    have h : (2 : ℝ) ≤ D := le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < M)
    exact_mod_cast h
  have hD0 : 0 < D := by omega
  have hD' : (D : ℝ) * M ≤ 2 * X := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ X / M)).le (Nat.cast_nonneg (α := ℝ) M)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at h
    unfold D
    linarith
  let p := packet s hL hdiv hD hX1 hsize
  have he : p.prob = (bin M L s).card / ((L : ℝ) * D) :=
    packet_prob s hL hdiv hD hX1 hsize
  have hc : ((bin M L s).card : ℝ) ≤ L := by
    exact_mod_cast (card_filter_le (range L) _).trans_eq (card_range L)
  have hrd : (r : ℝ) ≤ D := le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < M)
  have hsmall : (r : ℝ) * p.prob ≤ 1 := by
    rw [he, ← mul_div_assoc, div_le_one (by positivity), mul_comm (L : ℝ)]
    exact mul_le_mul hrd hc (by positivity) (by positivity)
  have hq' := p.repeat_trials hM hr hsmall
  rw [hrM] at hq'
  obtain ⟨q, hq⟩ := hq'
  have hmass : (B : ℝ) * beta M L s / (4 * X * 2^s) ≤ (r : ℝ) * p.prob / 2 := by
    rw [he, ← hrM', beta]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hD' (Nat.cast_nonneg (α := ℝ) (bin M L s).card)]
  exact ⟨q, hmass.trans hq⟩

end ST.Packet
