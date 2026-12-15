import STKernel

/-! Nonnegative weights for the four signed coordinates of each Fourier grid point. -/

noncomputable section
namespace ST

def Grid.coord (k : ℕ) (z : ℂ) : ℝ :=
  match k with
  | 0 => z.re
  | 1 => -z.re
  | 2 => z.im
  | 3 => -z.im
  | _ => 0

def gridWeight (N M j k n : ℕ) : ℝ :=
  1 + if n ≤ M then Grid.coord k (e ((n : ℝ) * ((j : ℝ) / (N : ℝ)^3))) else 0

lemma gridWeight_mem (N M j k n : ℕ) : gridWeight N M j k n ∈ Set.Icc (0:ℝ) 2 := by
  let t := (n : ℝ) * ((j : ℝ) / (N : ℝ)^3)
  have hr := abs_le.mp ((Complex.abs_re_le_norm (e t)).trans (norm_e t).le)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (e t)).trans (norm_e t).le)
  change 1 + (if n ≤ M then Grid.coord k (e t) else 0) ∈ Set.Icc (0:ℝ) 2
  rw [Set.mem_Icc]
  split
  · unfold Grid.coord
    split <;> constructor <;> linarith
  · norm_num

end ST
