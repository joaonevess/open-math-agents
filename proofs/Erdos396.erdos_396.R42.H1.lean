import OMAReductions.R_Erdos396_erdos_396_R42

namespace A7E396R42

open Finset

lemma fac_lt (p L u : ℕ) (hp : p.Prime) (hu : 0 < u) (hL : u < p ^ L) :
    u.factorization p < L := by
  have h1 : p ^ u.factorization p ∣ u := Nat.ordProj_dvd u p
  have h2 : p ^ u.factorization p ≤ u := Nat.le_of_dvd hu h1
  exact (pow_lt_pow_iff_right₀ hp.one_lt).mp (lt_of_le_of_lt h2 hL)

lemma shift (p L q u : ℕ) (hp : p.Prime) (hu : 0 < u) (hL : u < p ^ L) :
    (p ^ L * q + u).factorization p = u.factorization p := by
  have hv := fac_lt p L u hp hu hL
  have hne : p ^ L * q + u ≠ 0 := by omega
  apply le_antisymm
  · by_contra h
    push_neg at h
    have hd : p ^ (u.factorization p + 1) ∣ p ^ L * q + u :=
      (hp.pow_dvd_iff_le_factorization hne).mpr h
    have hd2 : p ^ (u.factorization p + 1) ∣ p ^ L * q :=
      Dvd.dvd.mul_right (pow_dvd_pow p hv) q
    have hd3 : p ^ (u.factorization p + 1) ∣ u := (Nat.dvd_add_right hd2).mp hd
    have := (hp.pow_dvd_iff_le_factorization hu.ne').mp hd3
    omega
  · have hd1 : p ^ u.factorization p ∣ u := Nat.ordProj_dvd u p
    have hd2 : p ^ u.factorization p ∣ p ^ L * q := Dvd.dvd.mul_right (pow_dvd_pow p hv.le) q
    exact (hp.pow_dvd_iff_le_factorization hne).mp (dvd_add hd2 hd1)

lemma desc_fac (p k L q m : ℕ) (hp : p.Prime) (hkm : k < m) (hm : m < p ^ L) :
    ((p ^ L * q + m).descFactorial (k + 1)).factorization p =
      (m.descFactorial (k + 1)).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by rw [Finset.mem_range] at hi; omega),
    Nat.factorization_prod (fun i hi => by rw [Finset.mem_range] at hi; omega)]
  simp only [Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : p ^ L * q + m - i = p ^ L * q + (m - i) := by omega
  rw [this]
  exact shift p L q (m - i) hp (by omega) (by omega)

lemma part_ii (k n p L : ℕ) (hp : p.Prime) (hL : k + 1 < p ^ L) (hmod : n % p ^ L = k + 1) :
    (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
  have e : n = p ^ L * (n / p ^ L) + (k + 1) := by
    rw [← hmod]
    exact (Nat.div_add_mod n (p ^ L)).symm
  rw [e, desc_fac p k L (n / p ^ L) (k + 1) hp (by omega) hL, Nat.descFactorial_self]

/-- one digit position: the residue mod `p ^ i` is at least `p ^ i - p ^ a`. -/
lemma low_digit (p n a r i : ℕ) (hp : p.Prime) (hi1 : a < i) (hi2 : i ≤ a + r)
    (h : p ^ (a + r) ≤ n % p ^ (a + r) + p ^ a) : p ^ i ≤ n % p ^ i + p ^ a := by
  have hdvd : p ^ i ∣ p ^ (a + r) := pow_dvd_pow p hi2
  rw [← Nat.mod_mod_of_dvd n hdvd]
  set t := n % p ^ (a + r) with ht
  have htlt : t < p ^ (a + r) := Nat.mod_lt _ (pow_pos hp.pos _)
  set P := p ^ i
  set Q := p ^ (a + r - i)
  have hPQ : p ^ (a + r) = P * Q := by
    rw [← pow_add]; congr 1; omega
  have hP : 0 < P := pow_pos hp.pos _
  have hdiv : t / P < Q := (Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm]; omega)
  have hdm := Nat.div_add_mod t P
  have hPi : P = p ^ i := rfl
  by_contra hc
  push_neg at hc
  have h1 : P * (t / P) ≤ P * (Q - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : P * (Q - 1) + P = P * Q := by
    have : 1 ≤ Q := lt_of_le_of_lt (Nat.zero_le _) hdiv
    rw [← Nat.mul_succ]; congr 1; omega
  omega

lemma carry (p n a r : ℕ) (hp : p.Prime) (h : p ^ (a + r) ≤ n % p ^ (a + r) + p ^ a) :
    r ≤ (n.centralBinom).factorization p := by
  have hfp := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul,
    padicValNat_choose' (b := Nat.log p (n + n) + 1) (Nat.lt_succ_self _)]
  have hsub : Finset.Icc (a + 1) (a + r) ⊆
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hd := low_digit p n a r i hp (by omega) hi.2 h
    have hpa : 2 * p ^ a ≤ p ^ i := by
      calc 2 * p ^ a ≤ p * p ^ a := Nat.mul_le_mul_right _ hp.two_le
        _ = p ^ (a + 1) := by ring
        _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
    have hmain : p ^ i ≤ n % p ^ i + n % p ^ i := by omega
    have hle : n % p ^ i ≤ n := Nat.mod_le _ _
    have hlog : i ≤ Nat.log p (n + n) :=
      Nat.le_log_of_pow_le hp.one_lt (by omega)
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hmain⟩
  have := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at this
  omega

end A7E396R42

open A7E396R42 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R42.H1 := by
  have partB : ∀ p k n a : ℕ, p.Prime → k < n → k + 1 < p ^ a →
      n % p ^ (a + ((k + 1).factorial).factorization p) =
        (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1) →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p ∧
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p := by
    intro p k n a hp hkn hka hmod
    set v := ((k + 1).factorial).factorization p
    have hmoda : n % p ^ a = k + 1 := by
      rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p (Nat.le_add_right a v)), hmod,
        Nat.mul_add_mod_of_lt hka]
    have heq := part_ii k n p a hp hka hmoda
    refine ⟨heq, ?_⟩
    rw [heq]
    apply carry p n a v hp
    rw [hmod]
    have h1 : 1 ≤ p ^ v := Nat.one_le_pow _ _ hp.pos
    have : (p ^ v - 1) * p ^ a + p ^ a = p ^ (a + v) := by
      rw [pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1, mul_comm]
    omega
  refine ⟨fun p n a r hp h => carry p n a r hp h, partB, fun k n hkn h => ?_⟩
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hc0 : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  refine (Nat.factorization_le_iff_dvd hd0 hc0).mp (fun p => ?_)
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ n.descFactorial (k + 1)
    · rcases h p hp hpd with ⟨a, hka, hmod⟩ | hle
      · exact (partB p k n a hp hkn hka hmod).2
      · exact hle
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
