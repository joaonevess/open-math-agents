import OMAStatements.S_mo_36260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36260.main := by
  intro p n m _ Q
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ x : Fin (n + m) → ZMod p,
      ∑ a : ZMod p, (ZMod.stdAddChar (a * Q x) : ℂ) = if Q x = 0 then (p : ℂ) else 0 := by
    intro x
    have := AddChar.sum_mulShift (R := ZMod p) (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) (Q x)
      (ZMod.isPrimitive_stdAddChar p)
    simpa [ZMod.card] using this
  rw [eq_div_iff hp, Finset.sum_comm]
  simp_rw [key]
  rw [Fintype.card_subtype]
  simp [Finset.sum_ite, mul_comm]
