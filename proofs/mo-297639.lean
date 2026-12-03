import OMAStatements.S_mo_297639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r P S hsg
  have hS0 : S 0 = P := by
    simp [S, P]
  have h00 := hsg 0 0 le_rfl le_rfl
  rw [add_zero, hS0] at h00
  have hPP : ∀ x, P (P x) = P x := fun x => (congrArg (fun T => T x) h00).symm
  have hzt : ∀ t : ℝ, 0 ≤ t → S t = P.comp (S t) := by
    intro t ht
    have := hsg 0 t le_rfl ht
    rw [zero_add, hS0] at this
    exact this
  refine ⟨hS0, ?_, ?_, ?_⟩
  · intro t ht x
    exact ⟨S t x, (congrArg (fun T => T x) (hzt t ht)).symm⟩
  · rintro x ⟨y, rfl⟩
    rw [hS0]
    exact hPP y
  · constructor
    · intro h y
      refine ⟨y, ?_⟩
      rw [← hS0, h]
      rfl
    · intro hs
      ext x
      obtain ⟨y, rfl⟩ := hs x
      rw [hS0]
      exact hPP y
