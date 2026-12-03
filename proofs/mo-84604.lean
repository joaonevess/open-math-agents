import OMAStatements.S_mo_84604

namespace ZetaAux

lemma pt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b / (a + b) ≤ min a b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp
  · rw [div_le_iff₀ h]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]; nlinarith
    · rw [min_eq_right hab]; nlinarith

lemma pt_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ 2 * (a * b / (a + b)) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp
  · rw [← mul_div_assoc, le_div_iff₀ h]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]; nlinarith
    · rw [min_eq_right hab]; nlinarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_84604.main := by
  intro X _ a b ha hb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_le_sum fun x _ => ZetaAux.pt_le _ _ (ha x) (hb x)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => ZetaAux.pt_ge _ _ (ha x) (hb x)
  · intro c hc
    norm_num
    linarith
