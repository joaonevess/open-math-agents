import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

namespace A8E1052R11H2R4b

lemma pow_mod5 (p e : ℕ) (hp : p % 5 ≠ 0) : p ^ e % 5 = (p % 5) ^ (e % 4) % 5 := by
  have h4 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 5 <;> simp_all
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ e = 4 * q + r :=
    ⟨e / 4, e % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod e 4).symm⟩
  have her : (4 * q + r) % 4 = r := by omega
  rw [her, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 4), h4, one_pow, ← Nat.pow_mod]
  simp

end A8E1052R11H2R4b

open A8E1052R11H2R4b in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := by
  intro n hn h5 hno4 p hp
  have hp' := Finset.mem_erase.1 hp
  have hpf := Nat.mem_primeFactors.1 hp'.2
  have hpr := hpf.1
  have hp2 : p % 2 = 1 := Nat.odd_iff.1 (hpr.odd_of_ne_two hp'.1)
  have hp5 : p % 5 ≠ 0 := by
    intro h
    exact h5 ((Nat.dvd_of_mod_eq_zero h).trans hpf.2.1)
  have hn4 := hno4 p hp'.2 hp'.1
  set e := n.factorization p with he
  have hm := pow_mod5 p e hp5
  have hodd : p ^ e % 2 = 1 := by
    rw [Nat.pow_mod, hp2, one_pow]
    rfl
  have hne0 : p ^ e % 5 ≠ 0 := by
    rw [hm]
    have : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have : e % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 5 <;> interval_cases h' : e % 4 <;> simp_all
  refine ⟨by omega, ?_, ?_⟩
  · intro hr he2
    rw [hm, he2] at hn4
    rcases hr with hr | hr <;> rw [hr] at hn4 <;> simp at hn4
  · intro hr
    rw [Nat.even_iff]
    by_contra hodd'
    have : e % 4 = 1 ∨ e % 4 = 3 := by omega
    rw [hm, hr] at hn4
    rcases this with h | h <;> rw [h] at hn4 <;> simp at hn4
