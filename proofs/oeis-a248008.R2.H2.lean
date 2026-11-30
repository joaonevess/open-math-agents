import OMAReductions.R_oeis_a248008_R2

namespace A8A248008H2

open ArithmeticFunction

lemma sigma_geom (l k : ℕ) (hl : l.Prime) : sigma 1 (l ^ k) * (l - 1) + 1 = l ^ (k + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hl]
  have h := geom_sum_mul_add (l - 1) (k + 1)
  rwa [Nat.sub_add_cancel hl.one_lt.le] at h

lemma cop_pred (l : ℕ) (hl : 1 ≤ l) : Nat.Coprime l (l - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.coprime_self_add_left]
  exact Nat.coprime_one_left _

theorem main (l a c u V R : ℕ) (hl : l.Prime) (hlV : ¬ l ∣ V) (hlR : ¬ l ∣ R)
    (hVR : Nat.Coprime V R) (hV : Nat.Coprime V (sigma 1 V)) (hlu : ¬ l ∣ u)
    (hcu : sigma 1 V + (l - 1) * (l ^ a * V * R) = l ^ c * u)
    (hSV : Nat.Coprime (sigma 1 (l ^ (a + c))) V)
    (hpos : l ^ a * V * R < sigma 1 (l ^ (a + c)) * sigma 1 V) :
    ∃ m : ℕ, 0 < m ∧ m + l ^ a * V * R ∣ sigma 1 (m * (l ^ a * V * R)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = l ^ a * V * R := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = sigma 1 (l ^ (a + c)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sigma 1 V := ⟨_, rfl⟩
  rw [← hn]
  rw [← hn, ← hT] at hcu
  rw [← hn, ← hS, ← hT] at hpos
  rw [← hS] at hSV
  rw [← hT] at hV
  obtain ⟨m, hm⟩ : ∃ m, m = S * T - n := ⟨_, rfl⟩
  have hmn : m + n = S * T := by omega
  refine ⟨m, by omega, ?_⟩
  have hgeo := sigma_geom l (a + c) hl
  rw [← hS] at hgeo
  have hl1 : 1 ≤ l := hl.one_lt.le
  have key : (l - 1) * m + l ^ c * u = l ^ c * (l ^ (a + 1) * T) := by
    have e1 : l ^ c * (l ^ (a + 1) * T) = l ^ (a + c + 1) * T := by ring
    rw [e1, ← hgeo, ← hcu]
    have e2 : (S * (l - 1) + 1) * T = (S * T) * (l - 1) + T := by ring
    rw [e2, ← hmn]
    ring
  have hcop : Nat.Coprime (l ^ c) (l - 1) := Nat.Coprime.pow_left c (cop_pred l hl1)
  have hdvd : l ^ c ∣ (l - 1) * m := by
    have h0 : l ^ c ∣ (l - 1) * m + l ^ c * u := by
      rw [key]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h0
  obtain ⟨m', hm'⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have hlc : 0 < l ^ c := pow_pos hl.pos c
  have key2 : (l - 1) * m' + u = l ^ (a + 1) * T := by
    have h0 : l ^ c * ((l - 1) * m' + u) = l ^ c * (l ^ (a + 1) * T) := by
      rw [← key, hm']
      ring
    exact Nat.eq_of_mul_eq_mul_left hlc h0
  have hlm' : ¬ l ∣ m' := by
    intro h
    have h1 : l ∣ (l - 1) * m' + u := by
      rw [key2]
      exact Dvd.dvd.mul_right (dvd_pow_self l (Nat.succ_ne_zero a)) T
    exact hlu ((Nat.dvd_add_right (Dvd.dvd.mul_left h (l - 1))).mp h1)
  have hVm : Nat.Coprime V m := by
    have h1 : Nat.Coprime V (S * T) := Nat.Coprime.mul_right hSV.symm hV
    rw [← hmn] at h1
    have e : m + n = m + V * (l ^ a * R) := by
      rw [hn]
      ring
    rw [e] at h1
    exact (Nat.coprime_add_mul_left_right V m (l ^ a * R)).mp h1
  have hVm' : Nat.Coprime V m' := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hm'.symm) hVm
  have hprod : m * n = l ^ (a + c) * (V * (m' * R)) := by
    rw [hm', hn]
    ring
  have hc1 : Nat.Coprime (l ^ (a + c)) (V * (m' * R)) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro h
    rcases (Nat.Prime.dvd_mul hl).mp h with h | h
    · exact hlV h
    · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
      · exact hlm' h
      · exact hlR h
  have hc2 : Nat.Coprime V (m' * R) := Nat.Coprime.mul_right hVm' hVR
  rw [hprod, isMultiplicative_sigma.map_mul_of_coprime hc1,
    isMultiplicative_sigma.map_mul_of_coprime hc2, hmn, ← hS, ← hT, ← mul_assoc]
  exact dvd_mul_right _ _

end A8A248008H2

theorem OMA.solution : OMA.R_oeis_a248008_R2.H2 := A8A248008H2.main
