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

/-- Anchor 1 (definition lock, PDF p. 2): `t(K₂, W)` is the edge density of `W`. -/
theorem sanity_edge_density {N : ℕ} (W : StepGraphon N) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W =
      (∑ a : Fin N, ∑ b : Fin N, W.val a b) / ((N : ℝ) ^ 2) := by
  sorry

/-- Anchor 2 (PDF p. 2, "if `H` is Sidorenko, then it is strongly common"; PDF p. 6, "`P₃` is
Sidorenko"): the path `P₃` on 3 vertices is strongly common. -/
theorem sanity_p3_strongly_common : StronglyCommon (SimpleGraph.pathGraph 3) := by
  sorry

/-- Anchor 3 (Theorem 2.4, Goodman, PDF p. 6): `K₃ = C₃` is strongly common. -/
theorem sanity_k3_strongly_common : StronglyCommon (SimpleGraph.cycleGraph 3) := by
  sorry

/-- Anchor 4 (PDF p. 4, Thomason: `K₄` is uncommon; PDF p. 2, strongly common implies common;
PDF p. 3, Chen–Ma: the only strongly common graph containing a triangle is `K₃`): `K₄` is not
strongly common. Witness: the 2-step graphon with diagonal blocks `1/2` and off-diagonal blocks
`0` (edge density `1/4`), where
`t(K₄, W) + t(K₄, 1 - W) = 82/512 < 365/2048 = (1/4)^6 + (3/4)^6`. -/
theorem sanity_k4_not_strongly_common : ¬ StronglyCommon (⊤ : SimpleGraph (Fin 4)) := by
  sorry

/-- Anchor 5 (non-vacuity of the side conditions of `Question82`): `K₄` has no isolated vertex, is
not bipartite and is not isomorphic to an odd cycle, so by Anchor 4 the only clause of
`Question82` that `K₄` fails is strong commonality. -/
theorem sanity_k4_side_conditions :
    (∀ v : Fin 4, ∃ w : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj v w) ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsBipartite ∧
      (∀ m : ℕ, IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g SimpleGraph.cycleGraph (2 * m + 3))) := by
  sorry

/-- Anchor 6 (why `Question82` excludes isolated vertices): dropping that clause makes the
question trivial. The triangle plus one isolated vertex, on `Fin 4`, is non-bipartite, is not
isomorphic to an odd cycle, and is strongly common because isolated vertices change neither
`t(H, W)` nor `e(H)`. -/
theorem sanity_isolated_vertex_loophole :
    ∃ H : SimpleGraph (Fin 4),
      ¬ H.IsBipartite ∧
        (∀ m : ℕ, IsEmpty (H ≃g SimpleGraph.cycleGraph (2 * m + 3))) ∧
        StronglyCommon H := by
  sorry

/-- `true` iff the answer to Question 8.2 is YES. -/
def answer : Bool := sorry

/-- Question 8.2 of Behague, Morrison and Noel (`arXiv:2307.03788v1`, PDF p. 23), as a
truth-or-refutation target. -/
theorem main_target : if answer then Question82 else ¬ Question82 := by
  sorry

end BehagueMorrisonNoel230703788
