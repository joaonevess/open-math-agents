import OMAStatements.S_mo_472643

open OMA.S_mo_472643 in
theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ hp hp5 hℓ hℓ2 ⟨hab, hac, hbc⟩ hsum
  have hP : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have h16 : ¬ (ℓ : ℤ) ∣ 16 := by
    intro h
    have h' : ℓ ∣ 16 := by exact_mod_cast h
    have h2 : ℓ ∣ 2 ^ 4 := by norm_num; exact h'
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow h2))
  have hc : c ^ p = -(a ^ p + b ^ p) := by linarith
  have hΔ : (freyCurve a b p).Δ = 16 * (a ^ p * b ^ p * c ^ p) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, freyCurve]
    rw [hc]; ring
  have hc4 : (freyCurve a b p).c₄ = 16 * ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, freyCurve]
    ring
  have cop : ∀ x y : ℤ, IsCoprime x y → (ℓ : ℤ) ∣ x → (ℓ : ℤ) ∣ y → False :=
    fun x y h hx hy => hP.not_isUnit (h.isUnit_of_dvd' hx hy)
  constructor
  · intro hn hd
    rw [hΔ] at hd
    rcases hP.dvd_or_dvd hd with h | h
    · exact h16 h
    · have h1 := hP.dvd_of_dvd_pow h
      apply hn
      rcases hP.dvd_or_dvd h1 with h2 | h2
      · rcases hP.dvd_or_dvd h2 with h3 | h3
        · exact (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hP.dvd_of_dvd_pow h3) _) _)
        · exact (Dvd.dvd.mul_right (Dvd.dvd.mul_left (hP.dvd_of_dvd_pow h3) _) _)
      · exact Dvd.dvd.mul_left (hP.dvd_of_dvd_pow h2) _
  · intro habc hd
    rw [hc4] at hd
    rcases hP.dvd_or_dvd hd with h | hq
    · exact h16 h
    · rcases hP.dvd_or_dvd habc with h | hcc
      · rcases hP.dvd_or_dvd h with ha | hb
        · have hA : (ℓ : ℤ) ∣ a ^ p := Dvd.dvd.pow ha (by omega)
          have : (ℓ : ℤ) ∣ (b ^ p) ^ 2 := by
            have e : (b ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) - a ^ p * (a ^ p + b ^ p) := by ring
            rw [e]; exact dvd_sub hq (Dvd.dvd.mul_right hA _)
          exact cop a b hab ha (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow this))
        · have hB : (ℓ : ℤ) ∣ b ^ p := Dvd.dvd.pow hb (by omega)
          have : (ℓ : ℤ) ∣ (a ^ p) ^ 2 := by
            have e : (a ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) - b ^ p * (a ^ p + b ^ p) := by ring
            rw [e]; exact dvd_sub hq (Dvd.dvd.mul_right hB _)
          exact cop a b hab (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow this)) hb
      · have hC : (ℓ : ℤ) ∣ c ^ p := Dvd.dvd.pow hcc (by omega)
        rw [hc] at hC
        have hS : (ℓ : ℤ) ∣ a ^ p + b ^ p := by
          have := dvd_neg.mp hC
          exact this
        have hAB : (ℓ : ℤ) ∣ a ^ p * b ^ p := by
          have e : a ^ p * b ^ p = (a ^ p + b ^ p) ^ 2 - ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by ring
          rw [e]; exact dvd_sub (Dvd.dvd.pow hS (by norm_num)) hq
        rcases hP.dvd_or_dvd hAB with h | h
        · exact cop a c hac (hP.dvd_of_dvd_pow h) hcc
        · exact cop b c hbc (hP.dvd_of_dvd_pow h) hcc

