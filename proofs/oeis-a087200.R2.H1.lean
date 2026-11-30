import OMAReductions.R_oeis_a087200_R2

namespace A8A087200


lemma exists_above (P B : ℕ) : ∃ m, B < m ∧ (P + m).Prime := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (P + B + 1)
  exact ⟨p - P, by omega, by rwa [show P + (p - P) = p by omega]⟩

theorem h1 : ∀ n : ℕ, 1 ≤ n → 1 < OMA.S_oeis_a087200.firstM n ∧
    ∃ m : ℕ, OMA.S_oeis_a087200.firstM n < m ∧ (OMA.S_oeis_a087200.primorial n + m).Prime := by
  intro n _
  obtain ⟨m, hm1, hm2⟩ := exists_above (OMA.S_oeis_a087200.primorial n) 1
  have hmem : 1 < OMA.S_oeis_a087200.firstM n ∧ (OMA.S_oeis_a087200.primorial n + OMA.S_oeis_a087200.firstM n).Prime :=
    Nat.sInf_mem (s := {m : ℕ | 1 < m ∧ (OMA.S_oeis_a087200.primorial n + m).Prime}) ⟨m, hm1, hm2⟩
  exact ⟨hmem.1, exists_above (OMA.S_oeis_a087200.primorial n) (OMA.S_oeis_a087200.firstM n)⟩

end A8A087200

theorem OMA.solution : OMA.R_oeis_a087200_R2.H1 := A8A087200.h1
