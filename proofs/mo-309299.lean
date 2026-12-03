import OMAStatements.S_mo_309299

namespace ZetaAux

open scoped ENNReal

lemma walkCost_append {V : Type*} (w : V → V → ℝ≥0∞) (x z y : V) (p q : List V) :
    OMA.S_mo_309299.walkCost w x y (p ++ z :: q) =
      OMA.S_mo_309299.walkCost w x z p + OMA.S_mo_309299.walkCost w z y q := by
  induction p generalizing x with
  | nil => simp [OMA.S_mo_309299.walkCost]
  | cons a p ih => simp [OMA.S_mo_309299.walkCost, ih, add_assoc]

lemma shortest_le {V : Type*} (w : V → V → ℝ≥0∞) (x y : V) (p : List V) :
    OMA.S_mo_309299.shortest w x y ≤ OMA.S_mo_309299.walkCost w x y p :=
  iInf_le _ p

lemma shortest_triangle {V : Type*} (w : V → V → ℝ≥0∞) (x z y : V) :
    OMA.S_mo_309299.shortest w x y ≤
      OMA.S_mo_309299.shortest w x z + OMA.S_mo_309299.shortest w z y := by
  unfold OMA.S_mo_309299.shortest
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  rw [← walkCost_append]
  exact iInf_le _ _

lemma cost_ge {V : Type*} (w : V → V → ℝ≥0∞) (S : Set V) (a b : S) (p : List S) :
    OMA.S_mo_309299.shortest w a b ≤
      OMA.S_mo_309299.walkCost (OMA.S_mo_309299.terminalWeights w S) a b p := by
  induction p generalizing a with
  | nil => exact le_rfl
  | cons z rest ih =>
    simp only [OMA.S_mo_309299.walkCost]
    calc OMA.S_mo_309299.shortest w a b
        ≤ OMA.S_mo_309299.shortest w a z + OMA.S_mo_309299.shortest w z b :=
          shortest_triangle w a z b
      _ ≤ _ := add_le_add le_rfl (ih z)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_309299.main := by
  intro V _ w S h0 hs hconn x y
  have hxy : OMA.S_mo_309299.shortest w (x : V) y < ⊤ := by
    obtain ⟨p, hp⟩ := hconn x y
    exact lt_of_le_of_lt (ZetaAux.shortest_le w _ _ p) hp
  refine ⟨hxy, ?_⟩
  apply le_antisymm
  · exact ZetaAux.shortest_le (OMA.S_mo_309299.terminalWeights w S) x y []
  · unfold OMA.S_mo_309299.shortest
    exact le_iInf fun p => ZetaAux.cost_ge w S x y p
