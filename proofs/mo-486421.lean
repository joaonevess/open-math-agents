import OMAStatements.S_mo_486421

namespace ZetaAux

open CategoryTheory CategoryTheory.Functor

universe v w u₂ v₂

theorem costr_fibered {Z : Type w} [Category.{v} Z] {D : Type u₂} [Category.{v₂} D]
    (F : Z ⥤ D) (T : D) : IsFibered (CostructuredArrow.proj F T) := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro a R f
  change R ⟶ a.left at f
  let φ : CostructuredArrow.mk (F.map f ≫ a.hom) ⟶ a := CostructuredArrow.homMk f rfl
  refine ⟨CostructuredArrow.mk (F.map f ≫ a.hom), φ, ?_⟩
  have hl : (CostructuredArrow.proj F T).IsHomLift f φ := by
    have := IsHomLift.map (CostructuredArrow.proj F T) φ
    exact this
  exact
    { toIsHomLift := hl
      universal_property' := by
        intro a'' g φ' hφ'
        change a''.left ⟶ R at g
        have hφl : g ≫ f = φ'.left :=
          IsHomLift.eq_of_isHomLift (CostructuredArrow.proj F T) (g ≫ f) φ'
        have hw : F.map g ≫ F.map f ≫ a.hom = a''.hom := by
          have h1 := CostructuredArrow.w φ'
          rw [← hφl] at h1
          rw [← h1]
          simp
        let χ : a'' ⟶ CostructuredArrow.mk (F.map f ≫ a.hom) := CostructuredArrow.homMk g hw
        have hl2 : (CostructuredArrow.proj F T).IsHomLift g χ := by
          have := IsHomLift.map (CostructuredArrow.proj F T) χ
          exact this
        refine ⟨χ, ⟨hl2, ?_⟩, ?_⟩
        · apply CostructuredArrow.hom_ext
          show g ≫ f = φ'.left
          exact hφl
        · rintro y ⟨hy, -⟩
          apply CostructuredArrow.hom_ext
          have h2 := @IsHomLift.eq_of_isHomLift _ _ _ _ (CostructuredArrow.proj F T) a''
            (CostructuredArrow.mk (F.map f ≫ a.hom)) g y hy
          exact h2.symm }

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_486421.main := by
  intro S X X' f Z _ F _ _
  exact ⟨ZetaAux.costr_fibered F (CategoryTheory.Over.mk f), inferInstance⟩
