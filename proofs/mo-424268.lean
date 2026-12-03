import OMAStatements.S_mo_424268

namespace ZetaAux

open CategoryTheory

abbrev R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

theorem z1 {X Y Z : ModuleCat.{0} ℤ} (f : Y ⟶ Z) : (0 : X ⟶ Y) ≫ f = 0 :=
  Limits.zero_comp

theorem z2 {X Y Z : ModuleCat.{0} ℤ} (f : X ⟶ Y) : f ≫ (0 : Y ⟶ Z) = 0 :=
  Limits.comp_zero

noncomputable abbrev Cx (a : ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := R
  d i j := if i = a ∧ j = a + 1 then 𝟙 R else 0
  shape i j h := by
    have : ¬ (i = a ∧ j = a + 1) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [this]
  d_comp_d' i j k _ _ := by
    by_cases h1 : i = a ∧ j = a + 1
    · have : ¬ (j = a ∧ k = a + 1) := by omega
      simp [this]
    · simp [h1]

noncomputable def gmap : Cx 100 ⟶ Cx (-2) where
  f n := if n = -1 then 𝟙 R else 0
  comm' i j h := by
    have hj : j = i + 1 := h.symm
    subst hj
    simp only [Cx]
    by_cases h1 : i = -1
    · subst h1
      simp
    · by_cases h2 : i = 100
      · subst h2
        simp [h1]
      · by_cases h6 : i = -2
        · subst h6
          simp
        · have h7 : ¬ (i + 1 = -1) := by omega
          simp [h1, h2, h6, h7]

noncomputable def alpha : Homotopy (0 : Cx 100 ⟶ Cx 100) 0 where
  hom i j := if i = 0 ∧ j = -1 then 𝟙 R else 0
  zero i j h := by
    have : ¬ (i = 0 ∧ j = -1) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [this]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp [ComplexShape.up_Rel])]
    simp only [HomologicalComplex.zero_f_apply, Cx]
    by_cases h1 : i = 100
    · subst h1
      simp
    · by_cases h2 : i = 0
      · subst h2
        simp
      · simp [h1, h2]

noncomputable def beta : Homotopy gmap (0 : Cx 100 ⟶ Cx (-2)) where
  hom i j := if i = -1 ∧ j = -2 then 𝟙 R else 0
  zero i j h := by
    have : ¬ (i = -1 ∧ j = -2) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [this]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp [ComplexShape.up_Rel])]
    simp only [HomologicalComplex.zero_f_apply, Cx, gmap]
    by_cases h1 : i = -1
    · subst h1
      simp
    · by_cases h2 : i = -2
      · subst h2
        simp
      · simp [h1, h2]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by
  intro h
  have h1 := h (ZetaAux.Cx 100) (ZetaAux.Cx 100) (ZetaAux.Cx (-2)) 0 0 ZetaAux.gmap 0
    ZetaAux.alpha ZetaAux.beta
  have h2 := congrArg (fun H => H.hom 0 (-1)) h1
  simp [ZetaAux.alpha, ZetaAux.beta, ZetaAux.gmap] at h2
  have h3 := congrArg (fun f => ModuleCat.Hom.hom f (1 : ℤ)) h2
  simp at h3
