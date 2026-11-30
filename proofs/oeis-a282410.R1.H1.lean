import OMAReductions.R_oeis_a282410_R1
import Mathlib

namespace A8A282410

def ok (p : ℕ) : Bool :=
  (Nat.factorial (2 * p - 1) / (Nat.factorial (p - 1) * Nat.factorial p)) % p ^ 5 != 1

theorem all_ok : ∀ p < 1000, ok (p + 1) = true := by decide +kernel

theorem sol : ∀ p : ℕ, p.Prime → p ≤ 1000 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1 := by
  intro p hp hle
  have h1 : 1 ≤ p := hp.one_lt.le
  have hk : p - 1 ≤ 2 * p - 1 := by omega
  have hsub : 2 * p - 1 - (p - 1) = p := by omega
  have hc := Nat.choose_eq_factorial_div_factorial hk
  rw [hsub] at hc
  have h := all_ok (p - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at h
  simp only [ok, bne_iff_ne, ne_eq] at h
  rw [hc]
  exact h

end A8A282410

theorem OMA.solution : OMA.R_oeis_a282410_R1.H1 := A8A282410.sol
