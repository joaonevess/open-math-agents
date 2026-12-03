import OMAStatements.S_mo_419368

namespace ZetaAux419368

open OMA.S_mo_419368

lemma c_nonneg (d : ℕ) (A : Finset (Fin d)) : 0 ≤ c d A := by
  unfold c
  positivity

lemma c_inj (d : ℕ) : Function.Injective (c d) := by
  intro A B h
  unfold c at h
  have hcard : (Fintype.card (Finset (Fin d)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 := (div_left_inj' hcard).1 h
  exact (Fintype.equivFin (Finset (Fin d))).injective (Fin.ext (by exact_mod_cast h2))

lemma f_inj (d : ℕ) (x : Fin d) (A B : Finset (Fin d)) (h : f d A x = f d B x) : A = B := by
  have hA := c_nonneg d A
  have hB := c_nonneg d B
  unfold f at h
  by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp only [h1, h2, if_true, if_false] at h
  · exact c_inj d (by linarith)
  · exfalso; linarith
  · exfalso; linarith
  · exact c_inj d (by linarith)

end ZetaAux419368

theorem OMA.solution : type_of% @OMA.S_mo_419368.main := by
  classical
  intro d
  refine ⟨OMA.S_mo_419368.F d,
    fun xv => if h : ∃ A, OMA.S_mo_419368.f d A xv.1 = xv.2 then
      OMA.S_mo_419368.f d h.choose else 0, ?_, ?_⟩
  · intro A _
    refine ⟨OMA.S_mo_419368.f d A, ⟨A, rfl⟩, fun x _ => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have := ZetaAux419368.c_nonneg d A
      simp [OMA.S_mo_419368.f, hx]
      linarith
    · have := ZetaAux419368.c_nonneg d A
      simp [OMA.S_mo_419368.f, hx]
      linarith
  · rintro g ⟨A, rfl⟩ x
    have h : ∃ B, OMA.S_mo_419368.f d B x = OMA.S_mo_419368.f d A x := ⟨A, rfl⟩
    simp only [h, dif_pos]
    have := ZetaAux419368.f_inj d x _ _ h.choose_spec
    rw [this]
