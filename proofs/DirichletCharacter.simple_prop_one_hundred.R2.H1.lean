import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2

open ZetaZeros Filter Asymptotics

namespace A8RZ

lemma key (c a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) : (c - max ((c * a - s) / a) 0) * a ≤ s := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp [hs]
  · rcases le_total ((c * a - s) / a) 0 with h0 | h0
    · rw [max_eq_right h0]
      have h1 := (div_le_iff₀ h).1 h0
      linarith
    · rw [max_eq_left h0, sub_mul, div_mul_cancel₀ _ h.ne']
      linarith

lemma small (c a s ε j : ℝ) (hj : 0 < j) (hjε : 1 < ε * j) (ha : 0 ≤ a)
    (h : j * (c * a - s) ≤ a) : ‖max ((c * a - s) / a) 0‖ ≤ ε := by
  have hε : 0 < ε := by
    by_contra hn
    push_neg at hn
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ hε.le
  rcases eq_or_lt_of_le ha with h0 | h0
  · subst h0
    simp [hε.le]
  · rw [div_le_iff₀ h0]
    nlinarith [mul_nonneg (sub_nonneg.2 hjε.le) ha]

end A8RZ

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1 := by
  unfold OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1
  intro M _ χ h
  refine ⟨fun T => max (((1 : ℝ) * N (DirichletCharacter.LFunction χ) T (2 * T) -
      Ns (DirichletCharacter.LFunction χ) T (2 * T)) / N (DirichletCharacter.LFunction χ) T (2 * T)) 0,
    ?_, fun T _ => A8RZ.key _ _ _ (by positivity) (by positivity)⟩
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hj0 : (0 : ℝ) < j := lt_trans (by positivity) hj
  have hj1 : 1 ≤ j := by
    have : 0 < j := by exact_mod_cast hj0
    omega
  have hjε : 1 < ε * j := by
    rw [div_lt_iff₀ hε] at hj
    linarith
  obtain ⟨T₀, hT₀⟩ := h j hj1
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hh : ((j : ℝ) - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
      j * Ns (DirichletCharacter.LFunction χ) T (2 * T) := by
    have h0 := hT₀ T hT
    have e : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    rw [← e]
    exact_mod_cast h0
  simp only [Pi.one_apply, norm_one, mul_one]
  apply A8RZ.small _ _ _ _ _ hj0 hjε (by positivity)
  linarith
