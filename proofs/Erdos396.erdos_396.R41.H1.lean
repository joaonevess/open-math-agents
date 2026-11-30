import OMAReductions.R_Erdos396_erdos_396_R41

namespace A5E396R41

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
    push Not at h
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

end A5E396R41

open A5E396R41 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R41.H1 := by
  refine ⟨fun p L q u hp hu hL => ⟨fac_lt p L u hp hu hL, shift p L q u hp hu hL⟩,
    fun p k L q m hp hkm hm => desc_fac p k L q m hp hkm hm, fun k n hkn => ?_⟩
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hf0 : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hc0 : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hdvd : (k + 1).factorial ∣ n.descFactorial (k + 1) := Nat.factorial_dvd_descFactorial n (k + 1)
  refine ⟨fun p => (Nat.factorization_le_iff_dvd hf0 hd0).mpr hdvd p,
    fun p L hp hL hmod => part_ii k n p L hp hL hmod, fun h => ?_⟩
  refine (Nat.factorization_le_iff_dvd hd0 hc0).mp (fun p => ?_)
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ n.descFactorial (k + 1)
    · rcases h p hp hpd with ⟨L, hL, hmod, hle⟩ | hle
      · rw [part_ii k n p L hp hL hmod]
        exact hle
      · exact hle
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
