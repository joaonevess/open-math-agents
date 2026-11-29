import OMAStatements.S_mo_226848
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Divisibility.Basic

theorem OMA.solution : type_of% @OMA.S_mo_226848.main := by
  intro x y z _ _ _
  have e : 1 + y * z * (y + z) = (1 - x * y * z) + (x + y + z) * (y * z) := by ring
  have hm : x + y + z ∣ (x + y + z) * (y * z) := dvd_mul_right _ _
  constructor
  · rw [e]
    exact ⟨fun h => dvd_add h hm, fun h => by simpa using dvd_sub h hm⟩
  · intro h
    apply Nat.dvd_one.mp
    rw [← Int.natCast_dvd_natCast, Int.natCast_one]
    have hz : (Int.gcd (x + y) z : ℤ) ∣ z := Int.gcd_dvd_right _ _
    have hxy : (Int.gcd (x + y) z : ℤ) ∣ x + y := Int.gcd_dvd_left _ _
    have hp : (Int.gcd (x + y) z : ℤ) ∣ 1 - x * y * z := (dvd_add hxy hz).trans h
    have hq : (Int.gcd (x + y) z : ℤ) ∣ x * y * z := dvd_mul_of_dvd_right hz _
    simpa using dvd_add hp hq
