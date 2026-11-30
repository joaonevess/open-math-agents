import OMAReductions.R_oeis_a330488_R1

namespace A5Adm

theorem not_dvd_of_prime_ne {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hne : l ≠ p) : ¬ l ∣ p :=
  fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp h)

theorem not_dvd_45 {l : ℕ} (hl : l.Prime) (h3 : l ≠ 3) (h5 : l ≠ 5) : ¬ l ∣ 45 := by
  intro h
  have h' : l ∣ 3 * (3 * 5) := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hl).mp h' with h1 | h1
  · exact not_dvd_of_prime_ne hl (by norm_num) h3 h1
  rcases (Nat.Prime.dvd_mul hl).mp h1 with h2 | h2
  · exact not_dvd_of_prime_ne hl (by norm_num) h3 h2
  · exact not_dvd_of_prime_ne hl (by norm_num) h5 h2

end A5Adm

theorem OMA.solution : OMA.R_oeis_a330488_R1.H1 := by
  show ∀ ℓ : ℕ, ℓ.Prime → ∃ q : ℕ, 0 < q ∧
    ¬ ℓ ∣ q ∧ ¬ ℓ ∣ (18 * q - 1) ∧ ¬ ℓ ∣ (18 * q + 1) ∧ ¬ ℓ ∣ (37 * q + 8)
  intro l hl
  by_cases h3 : l = 3
  · subst h3; exact ⟨2, by decide⟩
  by_cases h5 : l = 5
  · subst h5; exact ⟨4, by decide⟩
  by_cases h17 : l = 17
  · subst h17; exact ⟨2, by decide⟩
  by_cases h19 : l = 19
  · subst h19; exact ⟨2, by decide⟩
  refine ⟨1, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact Nat.Prime.not_dvd_one hl
  · exact A5Adm.not_dvd_of_prime_ne hl (by norm_num) h17
  · exact A5Adm.not_dvd_of_prime_ne hl (by norm_num) h19
  · exact A5Adm.not_dvd_45 hl h3 h5
