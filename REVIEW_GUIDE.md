# Review guide: Non-Bipartite Strongly Common Graphs Beyond Odd Cycles (Behague, Morrison, and Noel Question 8.2)

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2307.03788](https://arxiv.org/abs/2307.03788)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 127 | `2b6aa71bea9737bb99b0bee5754696ff3952485ab505d40c5911c159f4bb93f4` |
| [`Defs.lean`](Defs.lean) | 76 | `d85ae1775f67b3a31f6813365c4599027d63928798343935229b34c553cb9c73` |
| [`comparator.json`](comparator.json) | 15 | `07ecaef4969b87adb402fa3a7b74253f739076fa635bb792054f037b79a734a3` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `BehagueMorrisonNoel230703788.main_target`
- **Exported answer/definition(s):** `BehagueMorrisonNoel230703788.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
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
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 proof over Mathlib alone (axioms propext, Classical.choice, Quot.sound) settling BehagueMorrisonNoel230703788.main_target with answer = true via C_4 ⊔ C_9.
- **Statement divergences from source paper:** By L^1-density of uniform step graphons for homomorphism densities of finite simple graphs, strong commonality is formalized equivalently over arbitrary N-step symmetric graphons (N >= 1).

## 3. Proof architecture and module map

Total Lean source: **7 modules** (**1,251 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Analytic.lean`](Analytic.lean) | 503 | Main result: `main_ineq`, i.e. `tr A⁴ · tr A⁹ + tr B⁴ · tr B⁹ ≥ p¹³ + q¹³` for `A = W / N`, — `lemma6` (L19), `scalar_case2` (L30), `scalar_main` (L60), `spectral_pkg` (L87), `trace_conj_pow` (L98), `quad_conj` (L112), +27 more |
| [`Challenge.lean`](Challenge.lean) | 127 | `StepGraphon` (L21), `StepGraphon.compl` (L28), `StepGraphon.edgeWeight` (L35), `edgeFinsetOf` (L39), `edgeCount` (L44), `homDensity` (L48), +10 more |
| [`Common.lean`](Common.lean) | 16 | `nmat` (L9), `edens` (L13) |
| [`CycleTrace.lean`](CycleTrace.lean) | 66 | `path_sum` (L18), `cycle_sum_eq_trace` (L51) |
| [`Defs.lean`](Defs.lean) | 76 | `StepGraphon` (L21), `StepGraphon.compl` (L28), `StepGraphon.edgeWeight` (L35), `edgeFinsetOf` (L39), `edgeCount` (L44), `homDensity` (L48), +2 more |
| [`Solution.lean`](Solution.lean) | 30 | `answer` (L12), `witness_stronglyCommon` (L14), `question82_true` (L22), `main_target` (L26) |
| [`Witness.lean`](Witness.lean) | 433 | 1. Edge-weight and `Sym2` helpers — `sym2_map_mk` (L14), `edgeWeight_mk` (L19), `fin2Equiv` (L25), `edgeFinsetOf_k2` (L35), `edge_homDensity` (L43), `disjointUnionGraph` (L54), +21 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=7 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_strongly_common.py`](scripts/verify_strongly_common.py) (requires `pip install numpy scipy sympy`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms BehagueMorrisonNoel230703788.main_target'
```
