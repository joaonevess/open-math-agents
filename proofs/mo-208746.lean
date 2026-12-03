import OMAStatements.S_mo_208746
import Mathlib

namespace ZetaAux
open OMA.S_mo_208746

lemma rep_zero (E : Type) [Group E] : ¬ HasNontrivialRep E 0 := by
  rintro ⟨ρ, g, v, h⟩
  exact h (Subsingleton.elim _ _)

noncomputable def signRep : Representation ℂ (Equiv.Perm (Fin 3)) (Fin 1 → ℂ) where
  toFun σ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • LinearMap.id
  map_one' := by
    ext v i
    simp
  map_mul' a b := by
    ext v i
    simp
    ring

lemma sign_nontriv : HasNontrivialRep (Equiv.Perm (Fin 3)) 1 := by
  refine ⟨signRep, Equiv.swap 0 1, fun _ => 1, ?_⟩
  intro h
  have := congrFun h 0
  simp [signRep] at this
  norm_num at this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_208746.main := by
  intro G _ _ d _hd
  constructor
  · rintro ⟨E, _, _, π, _, _, k, hk, hE⟩
    have : k ≠ 0 := fun h => ZetaAux.rep_zero E (h ▸ hE)
    omega
  · intro h
    refine ⟨G × Equiv.Perm (Fin 3), inferInstance, inferInstance, MonoidHom.fst _ _, ?_, ?_, 1, h, ?_⟩
    · intro g
      exact ⟨(g, 1), rfl⟩
    · intro hle
      have h1 : ((1 : G), Equiv.swap (0 : Fin 3) 1) ∈ (MonoidHom.fst G (Equiv.Perm (Fin 3))).ker := by
        rw [MonoidHom.mem_ker]
        rfl
      have h2 := Subgroup.mem_center_iff.mp (hle h1) ((1 : G), Equiv.swap (1 : Fin 3) 2)
      have h3 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
        simpa using congrArg Prod.snd h2
      revert h3
      decide
    · obtain ⟨ρ, g, v, hv⟩ := ZetaAux.sign_nontriv
      refine ⟨ρ.comp (MonoidHom.snd G (Equiv.Perm (Fin 3))), (1, g), v, ?_⟩
      simpa using hv
