import OMAReductions.R_oeis_a367742_R1

namespace A9A367742

def F (n : ℕ) : ℕ := if n = 0 then 0 else if n % 2 = 0 then 2 ^ n else 3 * n

lemma F_even {n : ℕ} (h0 : n ≠ 0) (h : n % 2 = 0) : F n = 2 ^ n := by simp [F, h0, h]

lemma F_odd {n : ℕ} (h : n % 2 = 1) : F n = 3 * n := by
  have h0 : n ≠ 0 := by omega
  have h' : n % 2 ≠ 0 := by omega
  simp [F, h0, h']

lemma gcd_gt {a b d : ℕ} (ha : 0 < a) (hd : 1 < d) (h1 : d ∣ a) (h2 : d ∣ b) :
    1 < Nat.gcd a b :=
  lt_of_lt_of_le hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd h1 h2))

lemma valid : OMA.S_oeis_a367742.Valid F := by
  refine ⟨by simp [F], ?_, ?_, ?_⟩
  · intro i j hi hj hij
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
    · rw [F_even (by omega) hi2, F_even (by omega) hj2] at hij
      exact Nat.pow_right_injective (le_refl 2) hij
    · rw [F_even (by omega) hi2, F_odd hj2] at hij
      have h2 : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
      rw [hij] at h2
      omega
    · rw [F_odd hi2, F_even (by omega) hj2] at hij
      have h2 : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
      rw [← hij] at h2
      omega
    · rw [F_odd hi2, F_odd hj2] at hij
      omega
  · intro n hn
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · rw [F_even (by omega) h2]; positivity
    · rw [F_odd h2]; omega
  · intro n hn
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · rw [F_even (by omega) h2, F_even (by omega) (by omega : (n - 2) % 2 = 0),
        F_odd (by omega : (n - 1) % 2 = 1)]
      refine ⟨gcd_gt (by positivity) (by norm_num : 1 < 2) (dvd_pow_self 2 (by omega))
          (dvd_pow_self 2 (by omega)),
        gcd_gt (by positivity) (by norm_num : 1 < 2) (dvd_pow_self 2 (by omega)) (by omega), ?_⟩
      exact Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
    · rw [F_odd h2, F_odd (by omega : (n - 2) % 2 = 1),
        F_even (by omega) (by omega : (n - 1) % 2 = 0)]
      refine ⟨gcd_gt (by omega) (by norm_num : 1 < 3) (dvd_mul_right 3 n) (dvd_mul_right 3 _),
        gcd_gt (by omega) (by omega : 1 < n) (dvd_mul_left n 3) dvd_rfl, ?_⟩
      exact Nat.Coprime.pow_right (n - 1)
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm

end A9A367742

theorem OMA.solution : OMA.R_oeis_a367742_R1.H1 := ⟨A9A367742.F, A9A367742.valid⟩
