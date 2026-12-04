module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section

namespace BehagueMorrisonNoel230703788

/-- A uniform `N`-step graphon: a symmetric `[0, 1]`-valued kernel on `Fin N` (diagonal entries
allowed), representing the piecewise-constant graphon on the uniform partition of `[0, 1]` into `N`
intervals of measure `1 / N`. Uniform step functions are dense in `L¹([0, 1]²)` and homomorphism
densities are `L¹`-Lipschitz (Counting Lemma `|t(H, U) - t(H, V)| ≤ e(H) ‖U - V‖₁`), so a non-strict
polynomial inequality in finitely many homomorphism densities of `W` and `1 - W` holds for all
measurable graphons `W : [0, 1]² → [0, 1]` if and only if it holds for every `StepGraphon N`,
`N ≥ 1`. -/
structure StepGraphon (N : ℕ) where
  val : Fin N → Fin N → ℝ
  symm : ∀ i j, val i j = val j i
  nonneg : ∀ i j, 0 ≤ val i j
  le_one : ∀ i j, val i j ≤ 1

/-- The complementary step graphon `1 - W`. -/
def StepGraphon.compl {N : ℕ} (W : StepGraphon N) : StepGraphon N where
  val i j := 1 - W.val i j
  symm i j := by rw [W.symm i j]
  nonneg i j := sub_nonneg.mpr (W.le_one i j)
  le_one i j := sub_le_self 1 (W.nonneg i j)

/-- Unordered-pair edge weight induced by symmetry of `W`. -/
def StepGraphon.edgeWeight {N : ℕ} (W : StepGraphon N) : Sym2 (Fin N) → ℝ :=
  Sym2.lift ⟨W.val, W.symm⟩

/-- Finite undirected edge set of a simple graph `H` on `Fin n`. -/
noncomputable def edgeFinsetOf {n : ℕ} (H : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  open Classical in
  Finset.univ.filter (fun e => e ∈ H.edgeSet)

/-- Number of undirected edges `e(H) = |E(H)|`. -/
noncomputable def edgeCount {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
  (edgeFinsetOf H).card

/-- Homomorphism density `t(H, W) = N^{-n} ∑_{f : Fin n → Fin N} ∏_{uv ∈ E(H)} W(f(u), f(v))`. -/
noncomputable def homDensity {n N : ℕ} (H : SimpleGraph (Fin n)) (W : StepGraphon N) : ℝ :=
  (∑ f : Fin n → Fin N, ∏ e ∈ edgeFinsetOf H, W.edgeWeight (Sym2.map f e)) / ((N : ℝ) ^ n)

/-- Definition 1.3 of Behague, Morrison and Noel (*SIAM J. Discrete Math.* 38(3) (2024);
`arXiv:2307.03788v1`, PDF p. 2): a non-empty graph `H` is *strongly common* if
`t(H, W) + t(H, 1 - W) ≥ t(K₂, W)^{e(H)} + t(K₂, 1 - W)^{e(H)}` for every graphon `W`
(equivalently, for every `StepGraphon N` with `N ≥ 1`). Here `K₂ = (⊤ : SimpleGraph (Fin 2))`. -/
def StronglyCommon {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  0 < edgeCount H ∧
    ∀ (N : ℕ), 0 < N → ∀ (W : StepGraphon N),
      homDensity H W + homDensity H W.compl ≥
        homDensity (⊤ : SimpleGraph (Fin 2)) W ^ edgeCount H +
          homDensity (⊤ : SimpleGraph (Fin 2)) W.compl ^ edgeCount H

/-- Question 8.2 of Behague, Morrison and Noel (`arXiv:2307.03788v1`, Section 8, PDF p. 23):
*does there exist a non-bipartite strongly common graph `H` such that `H` is not isomorphic to an
odd cycle?* Odd cycles are `SimpleGraph.cycleGraph (2 * m + 3)`, `m ≥ 0`.

`H` is required to have no isolated vertices: `t(H, W)` and `e(H)` ignore isolated vertices, so
without this clause `C₅` plus an isolated vertex would be a trivial witness. Disconnected `H`
(without isolated vertices) are allowed, as in the source. -/
def Question82 : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) ∧
      ¬ H.IsBipartite ∧
      (∀ m : ℕ, IsEmpty (H ≃g SimpleGraph.cycleGraph (2 * m + 3))) ∧
      StronglyCommon H

end BehagueMorrisonNoel230703788
