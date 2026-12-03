import OMAStatements.S_oeis_a350542

open OMA.S_oeis_a350542

theorem A8Aux.key : ∀ n : ℕ, 6 < n → Twin n → n % 6 = 0 ∧ (n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3) := by
  intro n hn ⟨p1, p2⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at p1
  have a1 : ∀ q, 2 ≤ q → q < m → ¬ q ∣ m := fun q hq hlt h => by
    rcases p1.eq_one_or_self_of_dvd q h with h | h <;> omega
  have a2 : ∀ q, 2 ≤ q → q < m + 2 → ¬ q ∣ m + 2 := fun q hq hlt h => by
    rcases p2.eq_one_or_self_of_dvd q h with h | h <;> omega
  have b1 := a1 2 (by omega) (by omega)
  have b2 := a1 3 (by omega) (by omega)
  have b3 := a2 3 (by omega) (by omega)
  have b4 := a1 5 (by omega) (by omega)
  have b5 := a2 5 (by omega) (by omega)
  have c2 : m % 2 = 1 := by clear b2 b3 b4 b5 a1 a2 p1 p2; omega
  have c3 : m % 3 = 2 := by clear b1 b4 b5 a1 a2 p1 p2; omega
  have c5 : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 4 := by clear b1 b2 b3 a1 a2 p1 p2; omega
  clear b1 b2 b3 b4 b5 a1 a2 p1 p2
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a350542.main := by
  constructor
  · rintro x y z w hx ⟨tx, ty, tz, tw, hxy, hyz, hzw, -, -, -⟩
    have kx := A8Aux.key x hx tx
    have ky := A8Aux.key y (by omega) ty
    have kz := A8Aux.key z (by omega) tz
    have kw := A8Aux.key w (by omega) tw
    omega
  · refine ⟨12, 18, 30, 42, by norm_num, ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩, rfl⟩
    · norm_num [Twin]
    · norm_num [Twin]
    · norm_num [Twin]
    · norm_num [Twin]
    · intro n hn
      simp only [Finset.mem_Ioo] at hn
      obtain ⟨h1, h2⟩ := hn
      interval_cases n <;> norm_num [Twin]
    · intro n hn
      simp only [Finset.mem_Ioo] at hn
      obtain ⟨h1, h2⟩ := hn
      interval_cases n <;> norm_num [Twin]
    · intro n hn
      simp only [Finset.mem_Ioo] at hn
      obtain ⟨h1, h2⟩ := hn
      interval_cases n <;> norm_num [Twin]
