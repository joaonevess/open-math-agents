import OMAReductions.R_oeis_a111213_R1
import Mathlib

/-!
Dirichlet for the class `1 mod 4` (`Nat.infinite_setOfPred_prime_modEq_one`): the map
`p ↦ (p - 1) / 2` is injective on primes `p ≡ 1 (mod 4)` and sends each to an even `k`
with `2 k + 1 = p` prime.
-/

theorem OMA.solution : OMA.R_oeis_a111213_R1.H1 := by
  have h := Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)
  have hinj : Set.InjOn (fun p : ℕ => (p - 1) / 2) {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]} := by
    intro p hp q hq hpq
    simp only [Set.mem_setOf_eq, Nat.ModEq] at hp hq hpq
    have := hp.1.two_le
    have := hq.1.two_le
    omega
  refine Set.Infinite.mono ?_ (h.image hinj)
  rintro _ ⟨p, ⟨hp, hmod⟩, rfl⟩
  simp only [Nat.ModEq] at hmod
  have h2 := hp.two_le
  show Even ((p - 1) / 2) ∧ Nat.Prime (2 * ((p - 1) / 2) + 1)
  refine ⟨⟨(p - 1) / 4, by omega⟩, ?_⟩
  have h3 : 2 * ((p - 1) / 2) + 1 = p := by omega
  rw [h3]
  exact hp
