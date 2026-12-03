import OMAStatements.S_arxiv_2504_09429

namespace ZetaAux
open OMA.S_arxiv_2504_09429 Polynomial

lemma central_fac (n : ℕ) :
    (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
  have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rwa [show 2 * n - n = n by omega] at this

lemma dvd_central {p n : ℕ} (hp : p.Prime) (h1 : p ≤ 2 * n) (h2 : n < p) :
    p ∣ (2 * n).choose n := by
  have hd : p ∣ (2 * n).factorial := (hp.dvd_factorial).2 h1
  rw [← central_fac n] at hd
  have hn : ¬ p ∣ n.factorial := by rw [hp.dvd_factorial]; omega
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact h
    · exact absurd h hn
  · exact absurd h hn

lemma not_dvd_central {p n : ℕ} (hp : p.Prime) (h : 2 * n < p) :
    ¬ p ∣ (2 * n).choose n := by
  intro hd
  have h1 : p ∣ (2 * n).factorial := by
    rw [← central_fac n]
    exact (hd.mul_right _).mul_right _
  rw [hp.dvd_factorial] at h1
  omega

lemma mod_div_eq (a b p : ℕ) (hp : 0 < p) (h : a < p) :
    (a + p * b) % p = a ∧ (a + p * b) / p = b := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h, zero_add]

lemma lucas_central {p : ℕ} (hp : p.Prime) (u v : ℕ) (hu : u < p) :
    (2 * (u + p * v)).choose (u + p * v) ≡ (2 * u).choose u * (2 * v).choose v [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2 * (u + p * v)) (k := u + p * v)
  obtain ⟨hk1, hk2⟩ := mod_div_eq u v p hp.pos hu
  rw [hk1, hk2] at hL
  by_cases h2u : 2 * u < p
  · obtain ⟨hn1, hn2⟩ := mod_div_eq (2 * u) (2 * v) p hp.pos h2u
    have e : 2 * (u + p * v) = 2 * u + p * (2 * v) := by ring
    rw [e] at hL ⊢
    rw [hn1, hn2] at hL
    exact hL
  · obtain ⟨w, hw⟩ : ∃ w, 2 * u = p + w := ⟨2 * u - p, by omega⟩
    have hwp : w < p := by omega
    obtain ⟨hn1, hn2⟩ := mod_div_eq w (2 * v + 1) p hp.pos hwp
    have e : 2 * (u + p * v) = w + p * (2 * v + 1) := by linarith
    rw [e] at hL ⊢
    rw [hn1, hn2, Nat.choose_eq_zero_of_lt (by omega : w < u), zero_mul] at hL
    have hd : p ∣ (2 * u).choose u := dvd_central hp (by omega) hu
    have hr : (2 * u).choose u * (2 * v).choose v ≡ 0 [MOD p] :=
      (Nat.modEq_zero_iff_dvd).2 (dvd_mul_of_dvd_left hd _)
    exact hL.trans hr.symm

lemma coeff_trunc (p N : ℕ) : (truncation p).coeff N =
    if N < p then ((((2 * N).choose N) ^ 2 : ℕ) : ZMod p) else 0 := by
  unfold truncation
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

lemma natDeg {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    (truncation p).natDegree = (p - 1) / 2 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hmm : (p - 1) / 2 = p / 2 := by omega
  rw [hmm]
  have hz : ∀ N, p / 2 < N → (truncation p).coeff N = 0 := by
    intro N hN
    rw [coeff_trunc]
    split_ifs with hNp
    · have hd : p ∣ (2 * N).choose N := dvd_central hp (by omega) hNp
      exact (ZMod.natCast_eq_zero_iff _ _).2 (dvd_pow hd two_ne_zero)
    · rfl
  refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_le_iff_coeff_eq_zero).2 hz) ?_
  rw [coeff_trunc, if_pos (by omega)]
  intro h
  have := hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).1 h)
  exact not_dvd_central hp (by omega) this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09429.main := by
  intro p hp
  refine ⟨fun u v hu => ZetaAux.lucas_central hp u v hu, fun u v hu => ?_,
    fun n h1 h2 => ZetaAux.dvd_central hp h1 h2, fun h2p => ZetaAux.natDeg hp h2p⟩
  have := (ZetaAux.lucas_central hp u v hu).pow 2
  rwa [mul_pow] at this
