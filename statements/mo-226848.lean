import Mathlib.Data.Int.GCD

/-!
Source: https://mathoverflow.net/questions/226848
Credit: @joaonevess

The question asks: But what are the nontrivial conditions such that the divisibility holds ?
The divisibility in question is x+y+z dividing 1-xyz for nonzero integers x, y, z.
It also records that gcd(x+y,z) = 1 whenever the divisibility holds.

The reply gives a particular choice of x. The direct reduction used here gives the full
criterion: for fixed y and z, the admissible x are exactly the signed divisors of the
fixed integer 1+yz(y+z), shifted by −y−z, with x = 0 excluded. The divisor is the
integer x+y+z, and divisibility uses the usual integer convention even at zero.
The gcd is the nonnegative integer gcd, returned by Int.gcd as a natural number.
-/

namespace OMA.S_mo_226848

theorem main : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    ((x + y + z ∣ 1 - x * y * z) ↔ (x + y + z ∣ 1 + y * z * (y + z))) ∧
    ((x + y + z ∣ 1 - x * y * z) → Int.gcd (x + y) z = 1) := by
  sorry

end OMA.S_mo_226848
