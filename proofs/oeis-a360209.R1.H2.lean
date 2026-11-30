import OMAReductions.R_oeis_a360209_R1

namespace A9F360209

open OMA.S_oeis_a360209

def C (L : List ℕ) : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 1 0 + L.getD 0 0) ∧
    Nat.gcd m (L.getD 1 0) = 1 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m + L.getD 0 0 ∧ ¬ p ∣ L.getD 0 0}

lemma nonempty (L : List ℕ) (q : ℕ) (hq : q.Prime) (hd : q ∣ L.getD 1 0 + L.getD 0 0)
    (hn : ¬ q ∣ L.getD 1 0) : (C L).Nonempty := by
  have hq2 := hq.two_le
  have hqe : L.sum + 1 < q ^ (L.sum + 1) := Nat.lt_pow_self (by omega)
  have hpos : 0 < q ^ (L.sum + 1) := by positivity
  have hy : ¬ q ∣ L.getD 0 0 := by
    intro h
    apply hn
    have := Nat.dvd_sub hd h
    simpa using this
  refine ⟨q ^ (L.sum + 1), hpos, ?_, ?_, ?_, ?_⟩
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · have hdvd : q ∣ Nat.gcd (q ^ (L.sum + 1)) (L.getD 1 0 + L.getD 0 0) :=
      Nat.dvd_gcd (dvd_pow_self q (by omega)) hd
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) hdvd
    omega
  · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hn)
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show q ^ (L.sum + 1) + L.getD 0 0 ≠ 1 by omega)
    refine ⟨p, hp, hpd, fun hpy => ?_⟩
    have h1 : p ∣ q ^ (L.sum + 1) := by
      have := Nat.dvd_sub hpd hpy
      simpa using this
    have h2 : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h1)
    exact hy (h2 ▸ hpy)

lemma inv (k : ℕ) : ∃ q, q.Prime ∧ q ∣ (terms k).getD 1 0 + (terms k).getD 0 0 ∧
    ¬ q ∣ (terms k).getD 1 0 := by
  induction k with
  | zero =>
    refine ⟨3, by norm_num, ?_, ?_⟩
    · show 3 ∣ [2, 1].getD 1 0 + [2, 1].getD 0 0
      decide
    · show ¬ 3 ∣ [2, 1].getD 1 0
      decide
  | succ k ih =>
    obtain ⟨q, hq, hd, hn⟩ := ih
    have hmem : next (terms k) ∈ C (terms k) := Nat.sInf_mem (nonempty (terms k) q hq hd hn)
    obtain ⟨-, -, -, -, p, hp, hpd, hpn⟩ := hmem
    refine ⟨p, hp, ?_, ?_⟩
    · show p ∣ (next (terms k) :: terms k).getD 1 0 + (next (terms k) :: terms k).getD 0 0
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rwa [add_comm]
    · show ¬ p ∣ (next (terms k) :: terms k).getD 1 0
      simpa using hpn

end A9F360209

theorem OMA.solution : OMA.R_oeis_a360209_R1.H2 := by
  intro k
  obtain ⟨q, hq, hd, hn⟩ := A9F360209.inv k
  have hmem : OMA.S_oeis_a360209.next (OMA.S_oeis_a360209.terms k) ∈
      A9F360209.C (OMA.S_oeis_a360209.terms k) :=
    Nat.sInf_mem (A9F360209.nonempty _ q hq hd hn)
  exact ⟨hmem.1, hmem.2.1⟩
