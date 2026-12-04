module
public import Defs
public import Common
@[expose] public section

/-!
# Closed-walk sums are traces of matrix powers (`PROOF.md`, Lemma 1)
-/

namespace BehagueMorrisonNoel230703788
open Matrix

section cycle
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Path sums: summing the weight of all walks `f 0, …, f k` against a test function
`φ (f 0) (f k)` gives `∑ a b, (M ^ k) a b * φ a b`. -/
lemma path_sum (M : Matrix α α ℝ) (k : ℕ) (φ : α → α → ℝ) :
    ∑ f : Fin (k+1) → α, (∏ i : Fin k, M (f i.castSucc) (f i.succ)) * φ (f 0) (f (Fin.last k))
      = ∑ a, ∑ b, (M ^ k) a b * φ a b := by
  induction k generalizing φ with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+2) => α)).sum_comp, Fintype.sum_prod_type]
    have key : ∀ (a : α) (g : Fin (k+1) → α),
        (∏ i : Fin (k+1), M ((Fin.consEquiv (fun _ : Fin (k+2) => α)) (a, g) i.castSucc)
            ((Fin.consEquiv (fun _ : Fin (k+2) => α)) (a, g) i.succ))
          * φ ((Fin.consEquiv (fun _ : Fin (k+2) => α)) (a, g) 0)
              ((Fin.consEquiv (fun _ : Fin (k+2) => α)) (a, g) (Fin.last (k+1)))
        = (∏ i : Fin k, M (g i.castSucc) (g i.succ)) * (M a (g 0) * φ a (g (Fin.last k))) := by
      intro a g
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
        ← Fin.succ_castSucc, ← Fin.succ_last]
      ring
    simp only [key]
    have ih' : ∀ a : α, ∑ g : Fin (k+1) → α,
        (∏ i : Fin k, M (g i.castSucc) (g i.succ)) * (M a (g 0) * φ a (g (Fin.last k)))
        = ∑ x, ∑ y, (M ^ k) x y * (M a x * φ a y) := fun a => ih (fun x y => M a x * φ a y)
    simp only [ih']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

/-- Closed-walk sums are traces of powers: `∑_f ∏_{i ∈ ℤ/(k+1)} M (f i) (f (i+1)) = tr M^(k+1)`. -/
theorem cycle_sum_eq_trace (M : Matrix α α ℝ) (k : ℕ) :
    ∑ f : Fin (k+1) → α, ∏ i : Fin (k+1), M (f i) (f (i + 1)) = Matrix.trace (M ^ (k+1)) := by
  have h := path_sum M k (fun a b => M b a)
  calc ∑ f : Fin (k+1) → α, ∏ i : Fin (k+1), M (f i) (f (i + 1))
      = ∑ f : Fin (k+1) → α,
          (∏ i : Fin k, M (f i.castSucc) (f i.succ)) * M (f (Fin.last k)) (f 0) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.coeSucc_eq_succ, Fin.last_add_one]
    _ = ∑ a, ∑ b, (M^k) a b * M b a := h
    _ = Matrix.trace (M^(k+1)) := by
        simp only [Matrix.trace, Matrix.diag_apply, pow_succ, Matrix.mul_apply]

end cycle

end BehagueMorrisonNoel230703788
