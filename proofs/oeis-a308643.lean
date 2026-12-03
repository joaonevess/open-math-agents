import OMAStatements.S_oeis_a308643

namespace ZetaAux

open OMA.S_oeis_a308643

lemma three_le {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  obtain ⟨a, ha⟩ := ho
  have := hp.two_le
  omega

lemma third_eq (P Q : ℕ) : third (P + 1) (Q + 1) = P * Q - 1 := by
  simp [third]

lemma part1 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q) (hne : p ≠ q)
    (hr : (third p q).Prime) : IsTerm (p * q * third p q) := by
  have hp3 := three_le hp hpo
  have hq3 := three_le hq hqo
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
  rw [third_eq] at hr ⊢
  have hP : 2 ≤ P := by omega
  have hQ : 2 ≤ Q := by omega
  have hPQ : 4 ≤ P * Q := by nlinarith
  generalize hr' : P * Q - 1 = r at hr ⊢
  have hrdef : r + 1 = P * Q := by omega
  have hrp : r ≠ P + 1 := by
    intro h
    have : P * Q = P + 2 := by omega
    have h1 : P = 2 := by nlinarith
    have h2 : Q = 2 := by nlinarith
    exact hne (by omega)
  have hrq : r ≠ Q + 1 := by
    intro h
    have : P * Q = Q + 2 := by omega
    have h1 : Q = 2 := by nlinarith
    have h2 : P = 2 := by nlinarith
    exact hne (by omega)
  have hsum : (P + 1) + ((Q + 1) + r) = (P + 1) * (Q + 1) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hpo.mul hqo).mul (by
      rcases hr.eq_two_or_odd' with h | h
      · exfalso
        have : P * Q = 3 := by omega
        have : P ∣ 3 := ⟨Q, this.symm⟩
        have := Nat.le_of_dvd (by norm_num) this
        omega
      · exact h)
  · have hc1 : Nat.Coprime (P + 1) r := (Nat.coprime_primes hp hr).mpr (Ne.symm hrp)
    have hc2 : Nat.Coprime (Q + 1) r := (Nat.coprime_primes hq hr).mpr (Ne.symm hrq)
    have hc3 : Nat.Coprime (P + 1) (Q + 1) := (Nat.coprime_primes hp hq).mpr hne
    rw [Nat.squarefree_mul (Nat.Coprime.mul_left hc1 hc2), Nat.squarefree_mul hc3]
    exact ⟨⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
  · have := hp.two_le
    have := hq.two_le
    have := hr.two_le
    nlinarith [Nat.mul_le_mul ‹2 ≤ P + 1› ‹2 ≤ Q + 1›]
  · exact Nat.not_prime_mul (by have := hp.two_le; have := hq.two_le; nlinarith) hr.ne_one
  · have hpf : ((P + 1) * (Q + 1) * r).primeFactors = {P + 1, Q + 1, r} := by
      rw [Nat.primeFactors_mul (by positivity) hr.ne_zero,
        Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
        hr.primeFactors]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    have hPQne : P ≠ Q := by omega
    rw [hpf, Finset.sum_insert (by simp [hPQne, Ne.symm hrp]),
      Finset.sum_insert (by simp [Ne.symm hrq]), Finset.sum_singleton, hsum]
    exact Dvd.intro r rfl

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a308643.main := by
  refine ⟨fun p q hp hq hpo hqo hne hr => ZetaAux.part1 p q hp hq hpo hqo hne hr, ?_⟩
  intro hD p hp hpo
  have hp3 := ZetaAux.three_le hp hpo
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  have hdick := hD 2 ![1, P] ![0, -((P + 1 : ℕ) : ℤ)]
    (by
      intro i
      fin_cases i
      · simp
      · simp; omega)
    (by
      intro ℓ hℓ
      refine ⟨1, ?_⟩
      intro i hdvd
      fin_cases i
      · simp at hdvd
        exact hℓ.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hdvd)
      · simp at hdvd
        have := Int.eq_one_of_dvd_one (by positivity) (by simpa using hdvd : (ℓ : ℤ) ∣ 1)
        exact hℓ.one_lt.ne' (by exact_mod_cast this))
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hqD, hqN⟩ := hdick.exists_gt (max N (P + 1) + 2)
  have h0 := hqD 0
  have h1 := hqD 1
  simp at h0 h1
  have hq3 : 3 ≤ q := by omega
  have hqodd : Odd q := h0.odd_of_ne_two (by omega)
  have hthird : OMA.S_oeis_a308643.third (P + 1) q = (((P : ℤ)) * q + (-1 + -(P : ℤ))).toNat := by
    obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
    rw [ZetaAux.third_eq]
    have hPQ : 2 ≤ P * Q := by nlinarith
    have : ((P : ℤ) * ((Q + 1 : ℕ) : ℤ) + (-1 + -(P : ℤ))) = ((P * Q : ℕ) : ℤ) - 1 := by
      push_cast; ring
    rw [this]
    generalize P * Q = Z at hPQ ⊢
    omega
  rw [← hthird] at h1
  refine ⟨(P + 1) * q * OMA.S_oeis_a308643.third (P + 1) q, ⟨q, h0, hqodd, by omega, h1, rfl,
    ZetaAux.part1 (P + 1) q hp h0 hpo hqodd (by omega) h1⟩, ?_⟩
  have hr1 : 1 ≤ OMA.S_oeis_a308643.third (P + 1) q := h1.one_lt.le
  have : q ≤ (P + 1) * q * OMA.S_oeis_a308643.third (P + 1) q := by
    calc q = 1 * q * 1 := by ring
      _ ≤ (P + 1) * q * OMA.S_oeis_a308643.third (P + 1) q := by
        apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hr1
  omega
