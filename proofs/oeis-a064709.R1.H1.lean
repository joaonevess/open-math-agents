import OMAReductions.R_oeis_a064709_R1

namespace A9A064709

theorem smooth (x : ℕ) (h6 : 6 ∣ x) (hc : x.primeFactors.card = 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ x = 2 ^ a * 3 ^ b := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hc
  have h2d : 2 ∣ x := dvd_trans (by norm_num) h6
  have h3d : 3 ∣ x := dvd_trans (by norm_num) h6
  have h2 : 2 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hx0⟩
  have h3 : 3 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hx0⟩
  have hpf : x.primeFactors = {2, 3} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h2
      · exact h3
    · rw [hc, Finset.card_pair (by norm_num)]
  refine ⟨x.factorization 2, x.factorization 3,
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hx0).mp h2d,
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hx0).mp h3d, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx0]
  rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair (by norm_num)]

theorem pow3_mod8 (B : ℕ) : 3 ^ B % 8 = 1 ∨ 3 ^ B % 8 = 3 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [pow_succ]
    omega

theorem catQ (B C : ℕ) (hB : 1 ≤ B) (h : 3 ^ B + 1 = 2 ^ C) : 3 ^ B = 3 := by
  have h8 := pow3_mod8 B
  have h3 : 3 ≤ 3 ^ B := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  rcases (by omega : C ≤ 2 ∨ 3 ≤ C) with hC | hC
  · have : 2 ^ C ≤ 4 := by
      calc 2 ^ C ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hC
        _ = 4 := by norm_num
    omega
  · have h8d : 8 ∣ 2 ^ C := by
      have := pow_dvd_pow 2 hC
      simpa using this
    omega

theorem catP (A D : ℕ) (hA : 1 ≤ A) (h : 2 ^ A + 1 = 3 ^ D) : 2 ^ A = 2 ∨ 2 ^ A = 8 := by
  rcases (by omega : A ≤ 3 ∨ 4 ≤ A) with hA3 | hA4
  · interval_cases A
    · left
      norm_num
    · exfalso
      norm_num at h
      rcases Nat.eq_zero_or_pos D with hD | hD
      · subst hD
        norm_num at h
      · have : 3 ∣ 3 ^ D := dvd_pow_self 3 (by omega)
        omega
    · right
      norm_num
  · exfalso
    have h16 : 16 ∣ 2 ^ A := by
      have := pow_dvd_pow 2 hA4
      simpa using this
    have hD : 3 ^ D = (3 ^ 4) ^ (D / 4) * 3 ^ (D % 4) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (3 ^ 4) ^ (D / 4) := ⟨_, rfl⟩
    have hZ16 : Z % 16 = 1 := by
      rw [hZ, Nat.pow_mod]
      norm_num
    have hZ5 : Z % 5 = 1 := by
      rw [hZ, Nat.pow_mod]
      norm_num
    rw [← hZ] at hD
    obtain ⟨r, hr⟩ : ∃ r, r = D % 4 := ⟨_, rfl⟩
    have hr4 : r < 4 := by
      rw [hr]
      exact Nat.mod_lt _ (by norm_num)
    rw [← hr] at hD
    rw [hD] at h
    interval_cases r
    · simp only [pow_zero, mul_one] at h
      have h5 : 5 ∣ 2 ^ A := by omega
      have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h5
      omega
    · simp only [pow_one] at h
      omega
    · norm_num at h
      omega
    · norm_num at h
      omega

theorem cat (A B C D : ℕ) (h : 2 ^ A * 3 ^ B + 1 = 2 ^ C * 3 ^ D) :
    2 ^ A * 3 ^ B = 1 ∨ 2 ^ A * 3 ^ B = 2 ∨ 2 ^ A * 3 ^ B = 3 ∨ 2 ^ A * 3 ^ B = 8 := by
  rcases Nat.eq_zero_or_pos A with hA | hA
  · subst hA
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB
      left
      norm_num
    · have hD : D = 0 := by
        by_contra hD
        have h1 : 3 ∣ 2 ^ 0 * 3 ^ B := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        have h2 : 3 ∣ 2 ^ C * 3 ^ D := dvd_mul_of_dvd_right (dvd_pow_self 3 hD) _
        omega
      subst hD
      simp only [pow_zero, one_mul, mul_one] at h
      have := catQ B C hB h
      simp only [pow_zero, one_mul]
      omega
  · have hC : C = 0 := by
      by_contra hC
      have h1 : 2 ∣ 2 ^ A * 3 ^ B := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h2 : 2 ∣ 2 ^ C * 3 ^ D := dvd_mul_of_dvd_left (dvd_pow_self 2 hC) _
      omega
    subst hC
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB
      simp only [pow_zero, one_mul, mul_one] at h
      have := catP A D hA h
      simp only [pow_zero, mul_one]
      omega
    · exfalso
      have h1 : 3 ∣ 2 ^ A * 3 ^ B := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have hpos : 0 < 2 ^ A * 3 ^ B := by positivity
      rcases Nat.eq_zero_or_pos D with hD | hD
      · subst hD
        simp only [pow_zero, mul_one] at h
        omega
      · have h2 : 3 ∣ 2 ^ 0 * 3 ^ D := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        omega

end A9A064709

theorem OMA.solution : OMA.R_oeis_a064709_R1.H1 := by
  intro m hm
  obtain ⟨k, hk6, hkr⟩ : ∃ k, k < 6 ∧ 6 ∣ m + k := ⟨(6 - m % 6) % 6, by omega, by omega⟩
  rcases (by omega : k ≤ 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with hk | hk | hk | hk
  · exfalso
    obtain ⟨a, b, ha, hb, hx⟩ := A9A064709.smooth (m + k) hkr (hm k (by omega))
    obtain ⟨c, d, hc, hd, hx6⟩ :=
      A9A064709.smooth (m + (k + 6)) (by omega) (hm (k + 6) (by omega))
    obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
    obtain ⟨B, rfl⟩ : ∃ B, b = B + 1 := ⟨b - 1, by omega⟩
    obtain ⟨C, rfl⟩ : ∃ C, c = C + 1 := ⟨c - 1, by omega⟩
    obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
    have e1 : 2 ^ (A + 1) * 3 ^ (B + 1) = 6 * (2 ^ A * 3 ^ B) := by ring
    have e2 : 2 ^ (C + 1) * 3 ^ (D + 1) = 6 * (2 ^ C * 3 ^ D) := by ring
    rw [e1] at hx
    rw [e2] at hx6
    have hcat := A9A064709.cat A B C D (by omega)
    have p1 := hm (k + 1) (by omega)
    have p5 := hm (k + 5) (by omega)
    rcases hcat with h | h | h | h
    · rw [show m + (k + 1) = 7 by omega, Nat.Prime.primeFactors (by norm_num)] at p1
      simp at p1
    · rw [show m + (k + 1) = 13 by omega, Nat.Prime.primeFactors (by norm_num)] at p1
      simp at p1
    · rw [show m + (k + 1) = 19 by omega, Nat.Prime.primeFactors (by norm_num)] at p1
      simp at p1
    · rw [show m + (k + 5) = 53 by omega, Nat.Prime.primeFactors (by norm_num)] at p5
      simp at p5
  · subst hk
    obtain ⟨a, b, ha, hb, hx⟩ := A9A064709.smooth (m + 3) hkr (hm 3 (by omega))
    exact ⟨a, b, ha, hb, Or.inl hx⟩
  · subst hk
    obtain ⟨a, b, ha, hb, hx⟩ := A9A064709.smooth (m + 4) hkr (hm 4 (by omega))
    exact ⟨a, b, ha, hb, Or.inr (Or.inl hx)⟩
  · subst hk
    obtain ⟨a, b, ha, hb, hx⟩ := A9A064709.smooth (m + 5) hkr (hm 5 (by omega))
    exact ⟨a, b, ha, hb, Or.inr (Or.inr hx)⟩
