import OMAStatements.S_mo_444152

namespace ZetaAux
open CategoryTheory Limits

universe u v u' v'

variable {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C] (F : J ⥤ C)

def coneOfInitial (Z : C) (hZ : IsInitial Z) : Cone F where
  pt := Z
  π := { app := fun j => hZ.to (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ }

def isInitialCone (c : Cone F) (h : IsInitial c.pt) : IsInitial c :=
  IsInitial.ofUniqueHom (fun d => { hom := h.to d.pt, w := fun j => h.hom_ext _ _ })
    (fun d m => by
      apply ConeMorphism.ext
      exact h.hom_ext _ _)

def coconeOfTerminal (Z : C) (hZ : IsTerminal Z) : Cocone F where
  pt := Z
  ι := { app := fun j => hZ.from (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ }

def isTerminalCocone (c : Cocone F) (h : IsTerminal c.pt) : IsTerminal c :=
  IsTerminal.ofUniqueHom (fun d => { hom := h.from d.pt, w := fun j => h.hom_ext _ _ })
    (fun d m => by
      apply CoconeMorphism.ext
      exact h.hom_ext _ _)

end ZetaAux

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_444152.main := by
  intro J _ C _ F
  refine ⟨fun Z hZ => ⟨⟨ZetaAux.coneOfInitial F Z hZ, rfl,
      ⟨ZetaAux.isInitialCone F _ hZ⟩⟩, fun c => ⟨?_, ?_⟩⟩,
    fun Z hZ => ⟨⟨ZetaAux.coconeOfTerminal F Z hZ, rfl,
      ⟨ZetaAux.isTerminalCocone F _ hZ⟩⟩, fun c => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨hc⟩
    have i := hc.uniqueUpToIso (ZetaAux.isInitialCone F (ZetaAux.coneOfInitial F Z hZ) hZ)
    exact ⟨IsInitial.ofIso hZ ((Cones.forget F).mapIso i).symm⟩
  · rintro ⟨hp⟩
    exact ⟨ZetaAux.isInitialCone F c hp⟩
  · rintro ⟨hc⟩
    have i := hc.uniqueUpToIso
      (ZetaAux.isTerminalCocone F (ZetaAux.coconeOfTerminal F Z hZ) hZ)
    exact ⟨IsTerminal.ofIso hZ ((Cocones.forget F).mapIso i).symm⟩
  · rintro ⟨hp⟩
    exact ⟨ZetaAux.isTerminalCocone F c hp⟩
