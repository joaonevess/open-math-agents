import OMAStatements.S_mo_426532

open CategoryTheory Limits Opposite

namespace ZetaAux426532

universe u₁ u₂ u₃ u₄ v w

def isoX {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (X : C) :
    coyoneda.obj (op (L.obj X)) ≅ R ⋙ coyoneda.obj (op X) :=
  NatIso.ofComponents (fun Y => (a.homEquiv X Y).toIso) (by
    intro Y Y' f
    ext g
    exact a.homEquiv_naturality_right g f)

theorem main_aux :
    ∀ (C : Type u₁) [Category.{v} C] (D : Type u₂) [Category.{v} D]
      (J : Type u₃) [Category.{w} J] [HasColimitsOfShape J C]
      (L : C ⥤ D) (R : D ⥤ C) (a : L ⊣ R),
      ∀ (I : Type u₄) (X : I → C),
        JointlyReflectIsomorphisms (fun i => coyoneda.obj (op (X i))) →
        (∀ i, PreservesColimitsOfShape J (coyoneda.obj (op (X i)))) →
        (PreservesColimitsOfShape J R ↔
          ∀ i, PreservesColimitsOfShape J (coyoneda.obj (op (L.obj (X i))))) := by
  intro C _ D _ J _ _ L R a I X hjoint hX
  constructor
  · intro hR i
    have := hR
    have := hX i
    have : PreservesColimitsOfShape J (R ⋙ coyoneda.obj (op (X i))) := inferInstance
    exact preservesColimitsOfShape_of_natIso (isoX a (X i)).symm
  · intro H
    refine ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩
    have : ∀ i, PreservesColimit (K ⋙ R) (coyoneda.obj (op (X i))) :=
      fun i => (hX i).preservesColimit
    refine ⟨hjoint.jointlyReflectsColimit (G := K ⋙ R) (c := R.mapCocone c) ?_⟩
    intro i
    have := H i
    have : PreservesColimit K (R ⋙ coyoneda.obj (op (X i))) :=
      preservesColimit_of_natIso K (isoX a (X i))
    exact isColimitOfPreserves (R ⋙ coyoneda.obj (op (X i))) hc

end ZetaAux426532

theorem OMA.solution : type_of% @OMA.S_mo_426532.main :=
  fun C _ D _ J _ _ L R a I X => ZetaAux426532.main_aux C D J L R a I X
