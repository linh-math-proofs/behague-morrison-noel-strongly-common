module
public import Defs
public import Mathlib
@[expose] public section

namespace BehagueMorrisonNoel230703788

/-- The normalised matrix `A = W / N` of a step graphon (`PROOF.md`, Section 0). -/
noncomputable def nmat {N : ℕ} (W : StepGraphon N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => W.val i j / (N : ℝ)

/-- The edge density `p = t(K₂, W) = N⁻² ∑ W i j` (`PROOF.md`, Section 0). -/
noncomputable def edens {N : ℕ} (W : StepGraphon N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, W.val i j) / (N : ℝ) ^ 2

end BehagueMorrisonNoel230703788
