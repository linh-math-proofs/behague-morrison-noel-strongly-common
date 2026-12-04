module

public import Defs
public import Common
public import CycleTrace

@[expose] public section

namespace BehagueMorrisonNoel230703788

/-! ### 1. Edge-weight and `Sym2` helpers -/

@[simp]
lemma sym2_map_mk {α β : Type*} (f : α → β) (x y : α) :
    Sym2.map f s(x, y) = s(f x, f y) :=
  rfl

@[simp]
lemma edgeWeight_mk {N : ℕ} (W : StepGraphon N) (u v : Fin N) :
    W.edgeWeight s(u, v) = W.val u v :=
  rfl

/-! ### 2. Edge density `t(K₂, W) = edens W` -/

def fin2Equiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

lemma edgeFinsetOf_k2 :
    edgeFinsetOf (⊤ : SimpleGraph (Fin 2)) = {s(0, 1)} := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [edgeFinsetOf, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, Finset.mem_singleton]
  fin_cases u <;> fin_cases v <;> decide

theorem edge_homDensity {N : ℕ} (W : StepGraphon N) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W = edens W := by
  unfold homDensity edens
  rw [edgeFinsetOf_k2]
  congr 1
  rw [← (fin2Equiv (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [fin2Equiv]

/-! ### 3. Disjoint union of simple graphs and density multiplicativity -/

def disjointUnionGraph {n₁ n₂ : ℕ} (F₁ : SimpleGraph (Fin n₁)) (F₂ : SimpleGraph (Fin n₂)) :
    SimpleGraph (Fin (n₁ + n₂)) where
  Adj u v :=
    match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
    | Sum.inl u₁, Sum.inl v₁ => F₁.Adj u₁ v₁
    | Sum.inr u₂, Sum.inr v₂ => F₂.Adj u₂ v₂
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases h1 : finSumFinEquiv.symm u <;> cases h2 : finSumFinEquiv.symm v <;>
      simp only [h1, h2] at h ⊢
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by
    intro u h
    cases h1 : finSumFinEquiv.symm u with
    | inl u₁ =>
      simp only [h1] at h
      exact F₁.loopless.irrefl _ h
    | inr u₂ =>
      simp only [h1] at h
      exact F₂.loopless.irrefl _ h⟩

@[simp]
lemma disjointUnionGraph_adj {n₁ n₂ : ℕ}
    (F₁ : SimpleGraph (Fin n₁)) (F₂ : SimpleGraph (Fin n₂)) (u v : Fin (n₁ + n₂)) :
    (disjointUnionGraph F₁ F₂).Adj u v =
      match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
      | Sum.inl u₁, Sum.inl v₁ => F₁.Adj u₁ v₁
      | Sum.inr u₂, Sum.inr v₂ => F₂.Adj u₂ v₂
      | _, _ => False :=
  rfl

def inlEdge {n₁ n₂ : ℕ} : Sym2 (Fin n₁) → Sym2 (Fin (n₁ + n₂)) :=
  Sym2.map (fun u ↦ finSumFinEquiv (Sum.inl u))

def inrEdge {n₁ n₂ : ℕ} : Sym2 (Fin n₂) → Sym2 (Fin (n₁ + n₂)) :=
  Sym2.map (fun u ↦ finSumFinEquiv (Sum.inr u))

lemma inlEdge_injective {n₁ n₂ : ℕ} : Function.Injective (@inlEdge n₁ n₂) :=
  Sym2.map.injective (finSumFinEquiv.injective.comp Sum.inl_injective)

lemma inrEdge_injective {n₁ n₂ : ℕ} : Function.Injective (@inrEdge n₁ n₂) :=
  Sym2.map.injective (finSumFinEquiv.injective.comp Sum.inr_injective)

lemma disjoint_edgeFinset_inl_inr {n₁ n₂ : ℕ}
    (F₁ : SimpleGraph (Fin n₁)) (F₂ : SimpleGraph (Fin n₂)) :
    Disjoint ((edgeFinsetOf F₁).image inlEdge) ((edgeFinsetOf F₂).image inrEdge) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [Finset.mem_image] at he1 he2
  rcases he1 with ⟨e₁, _, rfl⟩
  rcases he2 with ⟨e₂, _, h_eq⟩
  revert h_eq
  refine Sym2.ind (fun a₁ b₁ ↦ ?_) e₁
  refine Sym2.ind (fun a₂ b₂ ↦ ?_) e₂
  intro h_eq
  rw [inlEdge, inrEdge, sym2_map_mk, sym2_map_mk, Sym2.eq_iff] at h_eq
  rcases h_eq with ⟨hL, _⟩ | ⟨hL, _⟩
  · exact Sum.inl_ne_inr (finSumFinEquiv.injective hL).symm
  · exact Sum.inl_ne_inr (finSumFinEquiv.injective hL).symm

lemma edgeFinsetOf_disjointUnionGraph {n₁ n₂ : ℕ}
    (F₁ : SimpleGraph (Fin n₁)) (F₂ : SimpleGraph (Fin n₂)) :
    edgeFinsetOf (disjointUnionGraph F₁ F₂) =
      (edgeFinsetOf F₁).image inlEdge ∪ (edgeFinsetOf F₂).image inrEdge := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [edgeFinsetOf, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_edgeSet, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hadj
    rw [disjointUnionGraph_adj] at hadj
    cases hu : finSumFinEquiv.symm u with
    | inl u₁ =>
      cases hv : finSumFinEquiv.symm v with
      | inl v₁ =>
        rw [hu, hv] at hadj
        left
        refine ⟨s(u₁, v₁), ?_, ?_⟩
        · simp [SimpleGraph.mem_edgeSet, hadj]
        · have hu' : finSumFinEquiv (Sum.inl u₁) = u := by rw [← hu, Equiv.apply_symm_apply]
          have hv' : finSumFinEquiv (Sum.inl v₁) = v := by rw [← hv, Equiv.apply_symm_apply]
          rw [inlEdge, sym2_map_mk, hu', hv']
      | inr v₂ =>
        rw [hu, hv] at hadj
        exact False.elim hadj
    | inr u₂ =>
      cases hv : finSumFinEquiv.symm v with
      | inl v₁ =>
        rw [hu, hv] at hadj
        exact False.elim hadj
      | inr v₂ =>
        rw [hu, hv] at hadj
        right
        refine ⟨s(u₂, v₂), ?_, ?_⟩
        · simp [SimpleGraph.mem_edgeSet, hadj]
        · have hu' : finSumFinEquiv (Sum.inr u₂) = u := by rw [← hu, Equiv.apply_symm_apply]
          have hv' : finSumFinEquiv (Sum.inr v₂) = v := by rw [← hv, Equiv.apply_symm_apply]
          rw [inrEdge, sym2_map_mk, hu', hv']
  · rintro (⟨e₁, he₁, h_eq⟩ | ⟨e₂, he₂, h_eq⟩)
    · revert he₁ h_eq
      refine Sym2.ind (fun a₁ b₁ ↦ ?_) e₁
      intro ha₁ h_eq
      simp only [SimpleGraph.mem_edgeSet] at ha₁
      rw [inlEdge, sym2_map_mk, Sym2.eq_iff] at h_eq
      rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [disjointUnionGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact ha₁
      · rw [disjointUnionGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact ha₁.symm
    · revert he₂ h_eq
      refine Sym2.ind (fun a₂ b₂ ↦ ?_) e₂
      intro ha₂ h_eq
      simp only [SimpleGraph.mem_edgeSet] at ha₂
      rw [inrEdge, sym2_map_mk, Sym2.eq_iff] at h_eq
      rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [disjointUnionGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact ha₂
      · rw [disjointUnionGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact ha₂.symm

theorem edgeCount_disjointUnionGraph {n₁ n₂ : ℕ}
    (F₁ : SimpleGraph (Fin n₁)) (F₂ : SimpleGraph (Fin n₂)) :
    edgeCount (disjointUnionGraph F₁ F₂) = edgeCount F₁ + edgeCount F₂ := by
  rw [edgeCount, edgeFinsetOf_disjointUnionGraph,
    Finset.card_union_of_disjoint (disjoint_edgeFinset_inl_inr F₁ F₂),
    Finset.card_image_of_injective _ inlEdge_injective,
    Finset.card_image_of_injective _ inrEdge_injective]
  rfl

def finAddFunEquiv (n₁ n₂ : ℕ) (α : Type*) :
    (Fin (n₁ + n₂) → α) ≃ (Fin n₁ → α) × (Fin n₂ → α) where
  toFun f := (fun u₁ ↦ f (finSumFinEquiv (Sum.inl u₁)), fun u₂ ↦ f (finSumFinEquiv (Sum.inr u₂)))
  invFun p w :=
    match finSumFinEquiv.symm w with
    | Sum.inl u₁ => p.1 u₁
    | Sum.inr u₂ => p.2 u₂
  left_inv f := by
    ext w
    cases hw : finSumFinEquiv.symm w with
    | inl u₁ =>
      simp only [hw]
      congr 1
      rw [← hw, Equiv.apply_symm_apply]
    | inr u₂ =>
      simp only [hw]
      congr 1
      rw [← hw, Equiv.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨f₁, f₂⟩
    apply Prod.ext
    · ext u₁; dsimp only; rw [Equiv.symm_apply_apply]
    · ext u₂; dsimp only; rw [Equiv.symm_apply_apply]

theorem homDensity_disjointUnionGraph {n₁ n₂ N : ℕ}
    (F₁ : SimpleGraph (Fin n₁)) (F₂ : SimpleGraph (Fin n₂)) (W : StepGraphon N) :
    homDensity (disjointUnionGraph F₁ F₂) W = homDensity F₁ W * homDensity F₂ W := by
  unfold homDensity
  rw [edgeFinsetOf_disjointUnionGraph, pow_add, ← mul_div_mul_comm]
  congr 1
  rw [← (finAddFunEquiv n₁ n₂ (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  have h_inl : ∀ (f₁ : Fin n₁ → Fin N) (f₂ : Fin n₂ → Fin N) (u : Fin n₁),
      (finAddFunEquiv n₁ n₂ (Fin N)).symm (f₁, f₂) (finSumFinEquiv (Sum.inl u)) = f₁ u := by
    intro f₁ f₂ u
    dsimp only [finAddFunEquiv, Equiv.coe_fn_symm_mk]
    rw [Equiv.symm_apply_apply]
  have h_inr : ∀ (f₁ : Fin n₁ → Fin N) (f₂ : Fin n₂ → Fin N) (u : Fin n₂),
      (finAddFunEquiv n₁ n₂ (Fin N)).symm (f₁, f₂) (finSumFinEquiv (Sum.inr u)) = f₂ u := by
    intro f₁ f₂ u
    dsimp only [finAddFunEquiv, Equiv.coe_fn_symm_mk]
    rw [Equiv.symm_apply_apply]
  have hprod_split : ∀ (f₁ : Fin n₁ → Fin N) (f₂ : Fin n₂ → Fin N),
      (∏ e ∈ (edgeFinsetOf F₁).image inlEdge ∪ (edgeFinsetOf F₂).image inrEdge,
        W.edgeWeight (Sym2.map ((finAddFunEquiv n₁ n₂ (Fin N)).symm (f₁, f₂)) e)) =
      (∏ e₁ ∈ edgeFinsetOf F₁, W.edgeWeight (Sym2.map f₁ e₁)) *
        (∏ e₂ ∈ edgeFinsetOf F₂, W.edgeWeight (Sym2.map f₂ e₂)) := by
    intro f₁ f₂
    rw [Finset.prod_union (disjoint_edgeFinset_inl_inr F₁ F₂),
      Finset.prod_image fun _ _ _ _ h ↦ inlEdge_injective h,
      Finset.prod_image fun _ _ _ _ h ↦ inrEdge_injective h]
    congr 1
    · refine Finset.prod_congr rfl fun e₁ _ ↦ ?_
      refine Sym2.ind (fun a₁ b₁ ↦ ?_) e₁
      rw [inlEdge, sym2_map_mk, sym2_map_mk, sym2_map_mk, edgeWeight_mk, edgeWeight_mk,
        h_inl, h_inl]
    · refine Finset.prod_congr rfl fun e₂ _ ↦ ?_
      refine Sym2.ind (fun a₂ b₂ ↦ ?_) e₂
      rw [inrEdge, sym2_map_mk, sym2_map_mk, sym2_map_mk, edgeWeight_mk, edgeWeight_mk,
        h_inr, h_inr]
  simp_rw [hprod_split, ← Finset.mul_sum, ← Finset.sum_mul]

/-! ### 4. Cycle edge count and trace density (`PROOF.md`, Lemma 1) -/

def cycleEdgeMap (m : ℕ) (i : Fin (m + 3)) : Sym2 (Fin (m + 3)) :=
  s(i, i + 1)

lemma cycleEdgeMap_injective (m : ℕ) : Function.Injective (cycleEdgeMap m) := by
  intro i j hij
  unfold cycleEdgeMap at hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hstep1 : j = j + 1 + 1 := by
      calc j = i + 1 := h2.symm
        _ = j + 1 + 1 := by rw [h1]
    have hstep2 : (0 : Fin (m + 3)) = (1 : Fin (m + 3)) + 1 := by
      calc (0 : Fin (m + 3)) = j - j := (sub_self j).symm
        _ = (j + (1 + 1)) - j := by rw [← add_assoc, ← hstep1]
        _ = (1 : Fin (m + 3)) + 1 := add_sub_cancel_left j (1 + 1)
    have hval : (0 : Fin (m + 3)).val = ((1 : Fin (m + 3)) + (1 : Fin (m + 3))).val :=
      congrArg Fin.val hstep2
    have h1val : (1 : Fin (m + 3)).val = 1 := by
      change 1 % (m + 3) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_zero, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hval
    omega

lemma edgeFinsetOf_cycleGraph (m : ℕ) :
    edgeFinsetOf (SimpleGraph.cycleGraph (m + 3)) = Finset.univ.image (cycleEdgeMap m) := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [edgeFinsetOf, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj, Finset.mem_image]
  constructor
  · rintro (huv | hvu)
    · refine ⟨v, ?_⟩
      unfold cycleEdgeMap
      have hu : v + 1 = u := by
        calc v + 1 = v + (u - v) := by rw [huv]
          _ = u := add_sub_cancel v u
      rw [hu, Sym2.eq_swap]
    · refine ⟨u, ?_⟩
      unfold cycleEdgeMap
      have hv : u + 1 = v := by
        calc u + 1 = u + (v - u) := by rw [hvu]
          _ = v := add_sub_cancel u v
      rw [hv]
  · rintro ⟨i, hi⟩
    unfold cycleEdgeMap at hi
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; exact add_sub_cancel_left i 1
    · left; exact add_sub_cancel_left i 1

theorem edgeCount_cycleGraph (m : ℕ) :
    edgeCount (SimpleGraph.cycleGraph (m + 3)) = m + 3 := by
  unfold edgeCount
  rw [edgeFinsetOf_cycleGraph, Finset.card_image_of_injective _ (cycleEdgeMap_injective m),
    Finset.card_fin]

theorem homDensity_cycleGraph (m : ℕ) {N : ℕ} (W : StepGraphon N) :
    homDensity (SimpleGraph.cycleGraph (m + 3)) W =
      Matrix.trace (nmat W ^ (m + 3)) := by
  unfold homDensity
  rw [edgeFinsetOf_cycleGraph, Finset.sum_div, ← cycle_sum_eq_trace (nmat W) (m + 2)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.prod_image fun _ _ _ _ h ↦ cycleEdgeMap_injective m h]
  have hprod :
      (∏ i : Fin (m + 3), nmat W (f i) (f (i + 1))) =
        (∏ i : Fin (m + 3), W.val (f i) (f (i + 1))) / (N : ℝ) ^ (m + 3) := by
    simp only [nmat, Matrix.of_apply, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  rfl

/-! ### 5. The witness `H = C₄ ⊔ C₉` on `Fin 13` (`PROOF.md`, Section 3) -/

abbrev witness : SimpleGraph (Fin (4 + 9)) :=
  disjointUnionGraph (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 9)

theorem witness_edgeCount : edgeCount witness = 13 := by
  rw [witness, edgeCount_disjointUnionGraph, edgeCount_cycleGraph 1, edgeCount_cycleGraph 6]

theorem witness_homDensity {N : ℕ} (W : StepGraphon N) :
    homDensity witness W =
      Matrix.trace (nmat W ^ 4) * Matrix.trace (nmat W ^ 9) := by
  rw [witness, homDensity_disjointUnionGraph, homDensity_cycleGraph 1, homDensity_cycleGraph 6]

theorem witness_no_isolated : ∀ v : Fin (4 + 9), ∃ w : Fin (4 + 9), witness.Adj v w := by
  intro v
  cases hv : finSumFinEquiv.symm v with
  | inl u₁ =>
    refine ⟨finSumFinEquiv (Sum.inl (u₁ + 1)), ?_⟩
    rw [witness, disjointUnionGraph_adj, hv, Equiv.symm_apply_apply]
    dsimp only
    rw [SimpleGraph.cycleGraph_adj]
    right
    exact add_sub_cancel_left u₁ 1
  | inr u₂ =>
    refine ⟨finSumFinEquiv (Sum.inr (u₂ + 1)), ?_⟩
    rw [witness, disjointUnionGraph_adj, hv, Equiv.symm_apply_apply]
    dsimp only
    rw [SimpleGraph.cycleGraph_adj]
    right
    exact add_sub_cancel_left u₂ 1

private lemma witness_inr_adj (i j : Fin 9) (h : j = i + 1) :
    witness.Adj (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) := by
  subst h
  rw [witness, disjointUnionGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  dsimp only
  rw [SimpleGraph.cycleGraph_adj]
  right
  exact add_sub_cancel_left i 1

private lemma witness_inl_adj (i j : Fin 4) (h : j = i + 1) :
    witness.Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) := by
  subst h
  rw [witness, disjointUnionGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  dsimp only
  rw [SimpleGraph.cycleGraph_adj]
  right
  exact add_sub_cancel_left i 1

theorem witness_not_bipartite : ¬ witness.IsBipartite := by
  rintro ⟨C⟩
  have hstep : ∀ (i j : Fin 9), j = i + 1 →
      (C (finSumFinEquiv (Sum.inr i))).val ≠ (C (finSumFinEquiv (Sum.inr j))).val :=
    fun i j hij heq ↦ C.valid (witness_inr_adj i j hij) (Fin.ext heq)
  have h0 := hstep 0 1 rfl; have h1 := hstep 1 2 rfl; have h2 := hstep 2 3 rfl
  have h3 := hstep 3 4 rfl; have h4 := hstep 4 5 rfl; have h5 := hstep 5 6 rfl
  have h6 := hstep 6 7 rfl; have h7 := hstep 7 8 rfl; have h8 := hstep 8 0 rfl
  have l0 := (C (finSumFinEquiv (Sum.inr 0))).isLt
  have l1 := (C (finSumFinEquiv (Sum.inr 1))).isLt
  have l2 := (C (finSumFinEquiv (Sum.inr 2))).isLt
  have l3 := (C (finSumFinEquiv (Sum.inr 3))).isLt
  have l4 := (C (finSumFinEquiv (Sum.inr 4))).isLt
  have l5 := (C (finSumFinEquiv (Sum.inr 5))).isLt
  have l6 := (C (finSumFinEquiv (Sum.inr 6))).isLt
  have l7 := (C (finSumFinEquiv (Sum.inr 7))).isLt
  have l8 := (C (finSumFinEquiv (Sum.inr 8))).isLt
  omega

private lemma cycle13_adj_val (x y : Fin 13) (h : (SimpleGraph.cycleGraph 13).Adj x y) :
    (x.val + 1) % 13 = y.val ∨ (y.val + 1) % 13 = x.val := by
  rw [SimpleGraph.cycleGraph_adj] at h
  rcases h with hxy | hyx
  · right
    have hx : y + 1 = x := by
      calc y + 1 = y + (x - y) := by rw [hxy]
        _ = x := add_sub_cancel y x
    rw [← hx, Fin.val_add]
    rfl
  · left
    have hy : x + 1 = y := by
      calc x + 1 = x + (y - x) := by rw [hyx]
        _ = y := add_sub_cancel x y
    rw [← hy, Fin.val_add]
    rfl

theorem witness_not_cycle :
    ∀ m : ℕ, IsEmpty (witness ≃g SimpleGraph.cycleGraph (2 * m + 3)) := by
  intro m
  refine ⟨fun f ↦ ?_⟩
  have hcard := Fintype.card_congr f.toEquiv
  simp only [Fintype.card_fin] at hcard
  have hm : m = 5 := by omega
  subst hm
  have a01 := cycle13_adj_val _ _ (f.map_rel_iff.mpr (witness_inl_adj 0 1 rfl))
  have a12 := cycle13_adj_val _ _ (f.map_rel_iff.mpr (witness_inl_adj 1 2 rfl))
  have a23 := cycle13_adj_val _ _ (f.map_rel_iff.mpr (witness_inl_adj 2 3 rfl))
  have a30 := cycle13_adj_val _ _ (f.map_rel_iff.mpr (witness_inl_adj 3 0 rfl))
  have hne02 : (f (finSumFinEquiv (Sum.inl 0))).val ≠ (f (finSumFinEquiv (Sum.inl 2))).val := by
    intro heq
    have hinj := f.injective (Fin.ext heq)
    have h02 : (0 : Fin 4) = 2 := Sum.inl_injective (finSumFinEquiv.injective hinj)
    revert h02; decide
  have hne13 : (f (finSumFinEquiv (Sum.inl 1))).val ≠ (f (finSumFinEquiv (Sum.inl 3))).val := by
    intro heq
    have hinj := f.injective (Fin.ext heq)
    have h13 : (1 : Fin 4) = 3 := Sum.inl_injective (finSumFinEquiv.injective hinj)
    revert h13; decide
  have l0 := (f (finSumFinEquiv (Sum.inl 0))).isLt
  have l1 := (f (finSumFinEquiv (Sum.inl 1))).isLt
  have l2 := (f (finSumFinEquiv (Sum.inl 2))).isLt
  have l3 := (f (finSumFinEquiv (Sum.inl 3))).isLt
  omega

end BehagueMorrisonNoel230703788
