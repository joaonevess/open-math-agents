import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1

namespace A8E891

lemma big_bound {u d : ℕ} (hu : 4 ≤ u) (hd : 3 ≤ d) : (u + 1) * d < u ^ d + 1 := by
  have h1 : d < 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ (d + 1) ≤ 2 ^ (2 * (d - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * (d - 1)) = 4 ^ (d - 1) := by rw [pow_mul]; norm_num
  have h4 : 4 ^ (d - 1) ≤ u ^ (d - 1) := Nat.pow_le_pow_left hu _
  have h5 : u ^ d = u ^ (d - 1) * u := by
    rw [← pow_succ]
    congr 1
    omega
  have h6 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
  have hX : 2 * d + 1 ≤ u ^ (d - 1) := by omega
  rw [h5]
  have := Nat.mul_le_mul_right u hX
  nlinarith

end A8E891

open A8E891 in
theorem OMA.solution :
    OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1.H1 := by
  intro u d hu heven hd hodd
  have hN1 : u ^ d + 1 ≠ 1 := by
    have : 0 < u ^ d := pow_pos (by omega) d
    omega
  set p := (u ^ d + 1).minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hN1
  have hpN : p ∣ u ^ d + 1 := Nat.minFac_dvd _
  by_contra hcon
  have huniq : ∀ {q : ℕ}, q.Prime → q ∣ u ^ d + 1 → q = p := by
    intro q hq hqN
    by_contra hne
    exact hcon ⟨p, q, hp, hq, Ne.symm hne, hpN, hqN⟩
  have hu1N : u + 1 ∣ u ^ d + 1 := by
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow u 1
  obtain ⟨a, ha⟩ : ∃ a, u ^ d + 1 = p ^ a :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq⟩
  obtain ⟨b, hb⟩ : ∃ b, u + 1 = p ^ b :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      (fun hq hqd => huniq hq (hqd.trans hu1N))⟩
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpN
    have h2u : 2 ∣ u ^ d := (even_iff_two_dvd.mp heven).trans (dvd_pow_self u (by omega))
    have := (Nat.dvd_add_right h2u).mp hpN
    omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hpu1 : p ∣ u + 1 := by
    have hq := Nat.minFac_prime (show u + 1 ≠ 1 by omega)
    have := huniq hq ((Nat.minFac_dvd _).trans hu1N)
    rw [← this]
    exact Nat.minFac_dvd _
  have hpu : ¬ p ∣ u := by
    intro h
    have := (Nat.dvd_add_right h).mp hpu1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  haveI := Fact.mk hp
  have hlte := padicValNat.pow_add_pow (p := p) hpodd hpu1 hpu hodd
  rw [one_pow, ha, hb, padicValNat.prime_pow, padicValNat.prime_pow] at hlte
  have hdle : p ^ padicValNat p d ≤ d :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hN : u ^ d + 1 = (u + 1) * p ^ padicValNat p d := by
    rw [ha, hb, hlte, pow_add]
  have hle : u ^ d + 1 ≤ (u + 1) * d := by
    rw [hN]
    exact Nat.mul_le_mul_left _ hdle
  have := big_bound hu hd
  omega
