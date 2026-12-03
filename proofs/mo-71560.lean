import OMAStatements.S_mo_71560

namespace ZetaAux

open OMA.S_mo_71560

abbrev S := Equiv.Perm (Fin 3)

def leftHom : S →* Equiv.Perm S := MulAction.toPermHom S S

def rightHom : Sᵐᵒᵖ →* Equiv.Perm S := MulAction.toPermHom Sᵐᵒᵖ S

lemma leftHom_apply (g p : S) : leftHom g p = g * p := rfl

lemma rightHom_apply (h : S) (p : S) : rightHom (MulOpposite.op h) p = p * h := rfl

def tangentEq : associatedTangent rightHom ≃ PointTangent where
  toFun _ := default
  invFun _ := Quot.mk _ (1, default)
  left_inv q := by
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨p, v⟩ := a
      apply Quot.sound
      refine ⟨p, ?_, Subsingleton.elim _ _⟩
      simp [rightHom_apply]
  right_inv _ := Subsingleton.elim _ _

def pointStr : EquivariantPointStructure S S S where
  left := leftHom
  right := rightHom
  torsor := by
    refine ⟨⟨1⟩, fun p q => ⟨p⁻¹ * q, ?_, ?_⟩⟩
    · show rightHom (MulOpposite.op (p⁻¹ * q)) p = q
      rw [rightHom_apply]; simp
    · intro h hh
      rw [rightHom_apply] at hh
      rw [← hh]; simp
  commutes := by
    intro g h p
    simp [leftHom_apply, rightHom_apply, mul_assoc]
  tangentIso := tangentEq
  tangentEquivariant := fun _ _ _ => Subsingleton.elim _ _

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro h
  obtain ⟨ρ, hρ⟩ := h ZetaAux.S ZetaAux.S ZetaAux.S ZetaAux.pointStr
  have key : ∀ g : ZetaAux.S, ((ρ g : Subgroup.center ZetaAux.S) : ZetaAux.S) = g := by
    intro g
    have := hρ g 1
    simpa [ZetaAux.pointStr, ZetaAux.leftHom_apply, ZetaAux.rightHom_apply] using this.symm
  have hc := (ρ (Equiv.swap 0 1)).2
  rw [key, Subgroup.mem_center_iff] at hc
  have := hc (Equiv.swap 1 2)
  revert this
  decide
