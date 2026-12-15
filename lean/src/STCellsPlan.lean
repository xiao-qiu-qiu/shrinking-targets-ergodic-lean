import STPacket

/-! Scheduling cells on disjoint dyadic shells. -/

noncomputable section
open Finset Filter Topology

namespace ST.Packet

def Separated (B : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → i + B ≤ j

def Playable (a : ℝ) (ρ : ℕ → ℝ) (A B i : ℕ) (q : ℝ) : Prop :=
  ∃ (M s : ℕ) (ε : ℝ) (p : Trial M s B ε), 0 < M ∧ q ≤ p.prob ∧
    ((i+B : ℕ) : ℝ)^(1-a) ≤ 4 * (A : ℝ) * 2^s ∧
    ∀ n ∈ Ico i (i+B), ρ n ≤ 1 / (2 * (M : ℝ)) ∧ ε ≤ (n : ℝ)^(-a)

private lemma two_rpow_le {t : ℝ} (ht : t ≤ 1) : (2 : ℝ)^t ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht

private lemma shell_scale {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {z : ℝ} (hz : 1 < z) :
    ∃ e : ℕ, z ≤ ((2^e : ℕ) : ℝ)^t ∧ ((2^e : ℕ) : ℝ)^t < 2 * z := by
  have h : ∃ e : ℕ, z ≤ ((2^e : ℕ) : ℝ)^t :=
    ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))))).eventually
        (eventually_ge_atTop z) |>.exists
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  have he : Nat.find h ≠ 0 := by
    intro he
    have hz' := Nat.find_spec h
    rw [he] at hz'
    simp at hz'
    exact hz.not_ge hz'
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero he
  have hp := lt_of_not_ge (Nat.find_min h (show e < Nat.find h by omega))
  rw [he, pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (two_rpow_le ht') (by positivity))
    (mul_lt_mul_of_pos_left hp (by norm_num))

private lemma shell_grid {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {A : ℕ} (hA : 1 < A) :
    ∃ N : ℕ → ℕ,
      (∀ s, A ≤ N s ∧ (A : ℝ) * 2^s ≤ (N s : ℝ)^(1-a) ∧
        ((2*N s : ℕ) : ℝ)^(1-a) ≤ 4 * A * (2 : ℝ)^s) ∧
      ∀ s t, s < t → 2 * N s ≤ N t := by
  have ht := sub_pos.mpr ha1
  have ht' : 1 - a ≤ 1 := by linarith
  have hz (s : ℕ) : 1 < (A : ℝ) * 2^s := by
    exact lt_of_lt_of_le (by exact_mod_cast hA : (1:ℝ) < A)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  choose e hlo hhi using fun s => shell_scale ht ht' (hz s)
  refine ⟨(fun s => 2 ^ e s), ?_, ?_⟩
  · intro s
    have h1 : (1:ℝ) ≤ ((2^e s : ℕ) : ℝ) := by
      exact_mod_cast one_le_pow₀ (by decide : 1 ≤ (2:ℕ))
    refine ⟨?_, hlo s, ?_⟩
    · have hle := Real.rpow_le_rpow_of_exponent_le h1 ht'
      rw [Real.rpow_one] at hle
      have hA' : (A : ℝ) ≤ ((2^e s : ℕ) : ℝ) :=
        (le_mul_of_one_le_right (Nat.cast_nonneg A) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
          ((hlo s).trans hle)
      exact_mod_cast hA'
    · rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
      exact (mul_le_mul (two_rpow_le ht') (hhi s).le (by positivity) (by norm_num)).trans
        (le_of_eq (by ring))
  · intro s t hst
    have hpow : 2 * ((A : ℝ) * 2^s) ≤ (A : ℝ) * 2^t := by
      rw [mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hst) (by positivity)
    have he : e s < e t := by
      by_contra! h
      have hx : ((2^e t : ℕ) : ℝ) ≤ ((2^e s : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
      exact ((hhi s).trans_le (hpow.trans (hlo t))).not_ge
        (Real.rpow_le_rpow (by positivity) hx ht.le)
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) he

private lemma shell_mass {a : ℝ} (ha1 : a < 1) {B N A s : ℕ} (hB : 0 < B) (hN : B ≤ N)
    (hlo : (A : ℝ) * 2^s ≤ (N : ℝ)^(1-a)) {β : ℝ} (hβ : 0 ≤ β) :
    (A : ℝ) * β / 16 ≤ ((N / B : ℕ) : ℝ) *
      ((B : ℝ) * β / (4 * ((2*N : ℕ) : ℝ)^a * 2^s)) := by
  have hN0 := hB.trans_le hN
  have hfloor : N ≤ 2 * (N / B) * B := by
    have h := Nat.le_mul_of_pos_right B (Nat.div_pos hN hB)
    have he := Nat.div_add_mod N B
    have hr := Nat.mod_lt N hB
    rw [Nat.mul_assoc, Nat.mul_comm (N / B)]
    omega
  have hf : (N : ℝ) ≤ 2 * ((N / B : ℕ) : ℝ) * B := by exact_mod_cast hfloor
  rw [Real.rpow_sub (by positivity), Real.rpow_one, le_div_iff₀ (by positivity)] at hlo
  have hpow : ((2*N : ℕ) : ℝ)^a ≤ 2 * (N : ℝ)^a := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (two_rpow_le ha1.le) (by positivity)
  have hh : (A : ℝ) * 2^s * ((2*N : ℕ) : ℝ)^a ≤ 4 * ((N / B : ℕ) : ℝ) * B := by
    linarith only [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (A : ℝ) * 2^s), hlo, hf]
  rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hβ]

private lemma shell {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {ρ : ℕ → ℝ} {A B N s M L : ℕ}
    (hM : 0 < M) (hL : 0 < L) (hdiv : ∀ d ∈ Ioc M (2*M), d ∣ L)
    (hB : 0 < B) (hMB : M ∣ B) (hN : B ≤ N)
    (hlo : (A : ℝ) * 2^s ≤ (N : ℝ)^(1-a)) (hhi : ((2*N : ℕ) : ℝ)^(1-a) ≤ 4 * A * (2 : ℝ)^s)
    (hslow : ∀ n ≥ N, ρ n ≤ 1 / (2 * (B : ℝ))) (hX : 2 * (B : ℝ) ≤ ((2*N : ℕ) : ℝ)^a) :
    ∃ (S : Finset ℕ) (q : ℝ), Separated B S ∧
      (∀ i ∈ S, N ≤ i ∧ i+B ≤ 2*N ∧ Playable a ρ A B i q) ∧
      (A : ℝ) * beta M L s / 16 ≤ ∑ _i ∈ S, q := by
  let f := fun j => N + j*B
  have hf : StrictMono f := fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hB) _
  obtain ⟨p, hp⟩ := cell_trial s hM hL hdiv hB hMB hX
  refine ⟨(range (N/B)).image f, p.prob, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp hj
    have hrt := hf.lt_iff_lt.mp hij
    have h := hf.monotone (show r+1 ≤ t from hrt)
    simpa only [f, Nat.succ_mul, Nat.add_assoc] using h
  · intro i hi
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
    have hstart : N ≤ f r := Nat.le_add_right _ _
    have he : f r + B ≤ 2*N := by
      have h := (Nat.le_div_iff_mul_le hB).mp (show r+1 ≤ N/B from mem_range.mp hr)
      rw [Nat.succ_mul] at h
      unfold f
      omega
    refine ⟨hstart, he, M, s, _, p, hM, le_rfl, ?_, ?_⟩
    · exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast he)
        (sub_nonneg.mpr ha1.le)).trans hhi
    intro n hn
    obtain ⟨hn, hn'⟩ := mem_Ico.mp hn
    have hn0 := hB.trans_le (hN.trans (hstart.trans hn))
    constructor
    · exact (hslow n (hstart.trans hn)).trans
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_of_dvd hB hMB)))
    · rw [one_div, ← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn'.le.trans he)
        (neg_nonpos.mpr ha.le)
  · rw [sum_const, card_image_of_injective _ hf.injective, card_range, nsmul_eq_mul]
    exact (shell_mass ha1 hB hN hlo (by unfold beta; positivity)).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))

private lemma combine_shells {a : ℝ} {ρ : ℕ → ℝ} {A B : ℕ} (hB : 0 < B)
    (N : ℕ → ℕ) (hn : ∀ s t, s < t → 2 * N s ≤ N t) (mass : ℕ → ℝ)
    (T : Finset ℕ)
    (h : ∀ s ∈ T, ∃ (S : Finset ℕ) (q : ℝ), Separated B S ∧
      (∀ i ∈ S, N s ≤ i ∧ i+B ≤ 2*N s ∧ Playable a ρ A B i q) ∧
      mass s ≤ ∑ _i ∈ S, q) :
    ∃ (S : Finset ℕ) (q : ℕ → ℝ), Separated B S ∧
      (∀ i ∈ S, (∃ s ∈ T, N s ≤ i) ∧ Playable a ρ A B i (q i)) ∧
      ∑ s ∈ T, mass s ≤ ∑ i ∈ S, q i := by
  induction T using induction_on_min with
  | empty => exact ⟨∅, fun _ => 0, by simp [Separated]⟩
  | insert s T hmin ih =>
    obtain ⟨S, q, hsep, hS, hq⟩ := ih (fun t ht => h t (mem_insert_of_mem ht))
    obtain ⟨U, p, hu, hU, hp⟩ := h s (mem_insert_self _ _)
    have hcross (i : ℕ) (hi : i ∈ U) (j : ℕ) (hj : j ∈ S) : i+B ≤ j := by
      obtain ⟨t, ht, hnt⟩ := (hS j hj).1
      exact (hU i hi).2.1.trans ((hn s t (hmin t ht)).trans hnt)
    have hdis : Disjoint U S := disjoint_left.mpr fun i hi hj => by
      have := hcross i hi i hj
      omega
    let q' := fun i => if i ∈ U then p else q i
    refine ⟨U ∪ S, q', ?_, ?_, ?_⟩
    · intro i hi j hj hij
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact hu i hi j hj hij
      · exact hcross i hi j hj
      · have := hcross j hj i hi
        omega
      · exact hsep i hi j hj hij
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · simp only [q', ite_eq_left hi]
        exact ⟨⟨s, mem_insert_self _ _, (hU i hi).1⟩, (hU i hi).2.2⟩
      · obtain ⟨⟨t, ht, hnt⟩, hplay⟩ := hS i hi
        simp only [q', ite_eq_right (disjoint_right.mp hdis hi)]
        exact ⟨⟨t, mem_insert_of_mem ht, hnt⟩, hplay⟩
    · have heU : ∑ i ∈ U, q' i = ∑ _i ∈ U, p :=
        sum_congr rfl fun i hi => by simp only [q', ite_eq_left hi]
      have heS : ∑ i ∈ S, q' i = ∑ i ∈ S, q i :=
        sum_congr rfl fun i hi => by simp only [q', ite_eq_right (disjoint_right.mp hdis hi)]
      rw [sum_insert (fun hs => (hmin s hs).false), sum_union hdis, heU, heS]
      exact add_le_add hp hq

/-- The generation can start after any prescribed prefix `K`. The sum of the
success probabilities is at least four times the desired number of active cells. -/
theorem plan {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0)) (g K : ℕ) :
    ∃ (A B : ℕ) (S : Finset ℕ) (q : ℕ → ℝ), g < A ∧ 0 < B ∧ Separated B S ∧
      (∀ i ∈ S, K ≤ i ∧ g ≤ i ∧ Playable a ρ A B i (q i)) ∧
      4 * (A : ℝ) * 2^(3*g) ≤ ∑ i ∈ S, q i := by
  obtain ⟨T, M, L, hT, hmass⟩ := large_bins (64 * 2^(3*g))
  let B := ∏ s ∈ T, M s
  have hB : 0 < B := prod_pos fun s hs => (hT s hs).1
  have h1 : ∀ᶠ n in atTop, ρ n ≤ 1 / (2 * (B : ℝ)) :=
    hρ.eventually (ge_mem_nhds (by positivity))
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * (B : ℝ) ≤ (n : ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.and h2)
  let A := J + K + g + B + 2
  have hA : 1 < A := by unfold A; omega
  obtain ⟨N, hN, hn⟩ := shell_grid ha ha1 hA
  let mass := fun s => (A : ℝ) * beta (M s) (L s) s / 16
  have hh (s : ℕ) (hs : s ∈ T) :
      ∃ (S : Finset ℕ) (q : ℝ), Separated B S ∧
        (∀ i ∈ S, N s ≤ i ∧ i+B ≤ 2*N s ∧ Playable a ρ A B i q) ∧
        mass s ≤ ∑ _i ∈ S, q := by
    obtain ⟨hm, hl, hd, _⟩ := hT s hs
    obtain ⟨hstart, hlo, hhi⟩ := hN s
    have hj : J ≤ N s := le_trans (by unfold A; omega) hstart
    exact shell ha ha1 hm hl hd hB (dvd_prod_of_mem M hs)
      (le_trans (by unfold A; omega) hstart) hlo hhi
      (fun n hn => (hJ n (hj.trans hn)).1) (hJ _ (by omega)).2
  obtain ⟨S, q, hs, hS, hsum⟩ := combine_shells hB N hn mass T hh
  refine ⟨A, B, S, q, by unfold A; omega, hB, hs, ?_, le_trans ?_ hsum⟩
  · intro i hi
    obtain ⟨⟨s, _, hsi⟩, hp⟩ := hS i hi
    have hA' := (hN s).1.trans hsi
    unfold A at hA'
    exact ⟨by omega, by omega, hp⟩
  · simp only [mass, div_eq_mul_inv, ← sum_mul, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℝ) A)]

end ST.Packet
