import OMAStatements.S_mo_106442

open OMA.S_mo_106442 CategoryTheory MonoidalCategory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106442.main) := by
  intro h
  let r : ((Bool : Type) ⊗ (Bool : Type) ⟶ (Bool : Type) ⊗ (Bool : Type)) :=
    TypeCat.ofHom (fun _ => ((true, true) : Bool × Bool))
  have hr : BraidRelation r := by
    unfold BraidRelation
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    rcases x with ⟨⟨a, b⟩, c⟩
    rfl
  have := h Type Bool r hr Bool (Iso.refl Bool) Equiv.boolNot.toIso
  have h2 : (ConcreteCategory.hom (TransportBraid r (Iso.refl Bool))) ((true, true) : Bool × Bool) =
      (ConcreteCategory.hom (TransportBraid r Equiv.boolNot.toIso)) ((true, true) : Bool × Bool) := by
    rw [this]
  change ((true, true) : Bool × Bool) = ((false, false) : Bool × Bool) at h2
  exact absurd (congrArg Prod.fst h2) (by decide)
