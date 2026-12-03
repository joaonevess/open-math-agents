import OMAStatements.S_oeis_a076099

namespace ZetaAux

open OMA.S_oeis_a076099

lemma firstUnused_one : firstUnused [1] = 2 := by
  unfold firstUnused
  apply IsLeast.csInf_eq
  constructor
  · simp
  · intro m hm
    simp at hm
    omega

lemma lastTerm_one : lastTerm 1 [] [] = 1 := by
  unfold lastTerm
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨by norm_num, by simp, ⟨1, by simp⟩⟩
  · intro m hm
    exact hm.1

lemma preceding_one : preceding 1 = [1] := by
  simp [preceding, initialTerms, lastTerm_one]

lemma lastTerm_two : lastTerm 2 [1] [2] = 8 := by
  unfold lastTerm
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by norm_num, by simp, ⟨4, by norm_num⟩⟩
  · intro m hm
    obtain ⟨h0, hmem, t, ht⟩ := hm
    by_contra hlt
    replace hlt := not_le.1 hlt
    simp at ht
    have ht4 : t ≤ 4 := by nlinarith
    interval_cases m <;> simp at hmem <;> interval_cases t <;> omega

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076099.main) := by
  intro h
  have h2 := h 2 (by norm_num)
  simp [ZetaAux.preceding_one, OMA.S_oeis_a076099.initialTerms,
    ZetaAux.firstUnused_one, ZetaAux.lastTerm_two] at h2
  rw [Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton,
    Nat.Prime.factorization_self Nat.prime_two] at h2
  norm_num at h2
