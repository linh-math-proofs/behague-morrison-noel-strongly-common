module

public import Defs
public import Analytic
public import Witness

@[expose] public section

namespace BehagueMorrisonNoel230703788

/-- The answer to Question 8.2 of Behague, Morrison and Noel is YES (`H = C₄ ⊔ C₉`). -/
def answer : Bool := true

theorem witness_stronglyCommon : StronglyCommon witness := by
  unfold StronglyCommon
  rw [witness_edgeCount]
  refine ⟨by norm_num, fun N hN W ↦ ?_⟩
  rw [witness_homDensity W, witness_homDensity W.compl,
    edge_homDensity W, edge_homDensity W.compl]
  exact main_ineq hN W

theorem question82_true : Question82 :=
  ⟨13, witness, witness_no_isolated, witness_not_bipartite,
    witness_not_cycle, witness_stronglyCommon⟩

theorem main_target : if answer then Question82 else ¬ Question82 := by
  simp only [answer, ↓reduceIte]
  exact question82_true

end BehagueMorrisonNoel230703788
