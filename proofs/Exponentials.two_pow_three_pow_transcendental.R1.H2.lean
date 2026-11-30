import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R1

namespace A9Exp2

lemma int_log_eq {A B : ℤ} (h : (A : ℝ) * Real.log 2 = (B : ℝ) * Real.log 3) : A = 0 ∧ B = 0 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have habs : ((A.natAbs : ℕ) : ℝ) * Real.log 2 = ((B.natAbs : ℕ) : ℝ) * Real.log 3 := by
    have := congrArg abs h
    rw [abs_mul, abs_mul, abs_of_pos l2, abs_of_pos l3] at this
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  have e := congrArg Real.exp habs
  rw [← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
    Real.exp_log (by positivity)] at e
  have natEq : (2 : ℕ) ^ A.natAbs = 3 ^ B.natAbs := by exact_mod_cast e
  have ha : A.natAbs = 0 := by
    by_contra hne
    have dvd : (2 : ℕ) ∣ 3 ^ B.natAbs := natEq ▸ dvd_pow_self 2 hne
    exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow dvd)
  rw [ha, pow_zero] at natEq
  have hb : B.natAbs = 0 := by
    by_contra hne
    have : 3 ≤ 3 ^ B.natAbs := Nat.le_self_pow hne 3
    omega
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

lemma rat_log_eq {s r : ℚ} (h : (s : ℝ) * Real.log 2 + (r : ℝ) * Real.log 3 = 0) :
    s = 0 ∧ r = 0 := by
  have hs : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := by
    rw [Rat.cast_def]
  have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    rw [Rat.cast_def]
  have hsd : (0 : ℝ) < s.den := by exact_mod_cast s.den_pos
  have hrd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have key : ((s.num * r.den : ℤ) : ℝ) * Real.log 2 = ((-(r.num * s.den)) : ℤ) * Real.log 3 := by
    rw [hs, hr] at h
    push_cast
    field_simp at h
    linarith
  obtain ⟨h1, h2⟩ := int_log_eq key
  have hrden : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have hsden : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.den_pos.ne'
  have hsn : s.num = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hrden
  have hrn : r.num = 0 := by
    have : r.num * s.den = 0 := by omega
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hsden
  exact ⟨Rat.num_eq_zero.mp hsn, Rat.num_eq_zero.mp hrn⟩

lemma linind_log : LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s r h
  rw [Rat.smul_def, Rat.smul_def] at h
  have h' : (((s : ℝ) * Real.log 2 + (r : ℝ) * Real.log 3 : ℝ) : ℂ) = 0 := by
    push_cast
    exact h
  exact rat_log_eq (by exact_mod_cast h')

lemma linind_one (t : ℝ) (ht : Irrational t) : LinearIndependent ℚ ![1, (t : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s r h
  rw [Rat.smul_def, Rat.smul_def, mul_one] at h
  have h' : (((s : ℝ) + (r : ℝ) * t : ℝ) : ℂ) = 0 := by
    push_cast
    exact h
  have h'' : (s : ℝ) + (r : ℝ) * t = 0 := by exact_mod_cast h'
  by_cases hr : r = 0
  · subst hr
    simp at h''
    exact ⟨h'', rfl⟩
  · exfalso
    apply ht
    refine ⟨-s / r, ?_⟩
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    push_cast
    field_simp
    linarith

end A9Exp2

theorem OMA.solution : OMA.R_Exponentials_two_pow_three_pow_transcendental_R1.H2 :=
  fun t ht => ⟨A9Exp2.linind_one t ht, A9Exp2.linind_log⟩
