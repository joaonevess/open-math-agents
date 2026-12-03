import OMAStatements.S_mo_475058

namespace ZetaAux

theorem prime_not_sq (p b : ℕ) (hp : p.Prime) (h : p = b ^ 2) : False := by
  rw [h] at hp
  exact Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2) hp

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_475058.main := by
  intro N
  obtain ⟨p, hp, hpN, hmod⟩ := Nat.exists_prime_gt_modEq_one N (by norm_num : (4:ℕ) ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  have h4 : p % 4 ≠ 3 := by
    have := hmod
    unfold Nat.ModEq at this
    omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h4
  refine ⟨p, a, b, hpN, hp, ?_, ?_, hab⟩
  · rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      subst h
      exact ZetaAux.prime_not_sq p b hp (by simpa using hab.symm)
    · exact h
  · rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      subst h
      exact ZetaAux.prime_not_sq p a hp (by simpa using hab.symm)
    · exact h
