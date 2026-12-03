import OMAStatements.S_mo_354480

open CategoryTheory Limits OMA.S_mo_354480

namespace ZetaAux354480

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {L : C ⥤ D} {R : D ⥤ C}

theorem cond_iff (a : L ⊣ R) (X Y : C) (g : L.obj X ⟶ L.obj Y) :
    g ≫ L.map (a.unit.app Y) = L.map (a.unit.app X) ≫ L.map (R.map g) ↔
    (a.unit.app X ≫ R.map g) ≫ a.unit.app (R.obj (L.obj Y)) =
      (a.unit.app X ≫ R.map g) ≫ R.map (L.map (a.unit.app Y)) := by
  have n1 : R.map g ≫ a.unit.app (R.obj (L.obj Y)) =
      a.unit.app (R.obj (L.obj X)) ≫ R.map (L.map (R.map g)) := a.unit.naturality (R.map g)
  have n2 : a.unit.app X ≫ a.unit.app (R.obj (L.obj X)) =
      a.unit.app X ≫ R.map (L.map (a.unit.app X)) := a.unit.naturality (a.unit.app X)
  constructor
  · intro H
    have H' := congrArg R.map H
    simp only [Functor.map_comp] at H'
    rw [Category.assoc, n1, ← Category.assoc, n2, Category.assoc, Category.assoc, ← H', ← Category.assoc]
  · intro H
    apply (a.homEquiv X _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    rw [Category.assoc, n1, ← Category.assoc, n2] at H
    simpa using H.symm


theorem main_aux (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
    (L : C ⥤ D) (R : D ⥤ C) (a : L ⊣ R) (Y : C) :
    Nonempty (IsLimit (unitFork a Y)) ↔
      ∀ (X : C) (g : L.obj X ⟶ L.obj Y),
        g ≫ L.map (a.unit.app Y) = L.map (a.unit.app X) ≫ L.map (R.map g) →
          ∃! f : X ⟶ Y, L.map f = g := by
  constructor
  · rintro ⟨hl⟩ X g hg
    have hc := (cond_iff a X Y g).1 hg
    obtain ⟨l, hl''⟩ : {l : X ⟶ Y // l ≫ a.unit.app Y = a.unit.app X ≫ R.map g} :=
      Fork.IsLimit.lift' hl (a.unit.app X ≫ R.map g) hc
    refine ⟨l, ?_, ?_⟩
    · apply (a.homEquiv X (L.obj Y)).injective
      simp only [Adjunction.homEquiv_unit]
      have h1 : l ≫ a.unit.app Y = a.unit.app X ≫ R.map (L.map l) := a.unit.naturality l
      rw [← h1]
      exact hl''
    · intro y hy
      apply Fork.IsLimit.hom_ext hl
      have h1 : y ≫ a.unit.app Y = a.unit.app X ≫ R.map (L.map y) := a.unit.naturality y
      show y ≫ a.unit.app Y = l ≫ a.unit.app Y
      rw [h1, hy, hl'']
  · intro H
    refine ⟨Fork.IsLimit.mk' _ (fun s => ?_)⟩
    set g := (a.homEquiv s.pt (L.obj Y)).symm (Fork.ι s) with hg
    have e : a.unit.app s.pt ≫ R.map g = Fork.ι s := by
      exact (Adjunction.homEquiv_unit a _ _ g).symm.trans ((a.homEquiv s.pt (L.obj Y)).apply_symm_apply (Fork.ι s))
    have hcond : g ≫ L.map (a.unit.app Y) = L.map (a.unit.app s.pt) ≫ L.map (R.map g) :=
      (cond_iff a s.pt Y g).2 (by rw [e]; exact Fork.condition s)
    have hex := H s.pt g hcond
    obtain ⟨hf, hu⟩ := Classical.choose_spec hex
    refine ⟨Classical.choose hex, ?_, ?_⟩
    · have h1 : Classical.choose hex ≫ a.unit.app Y =
          a.unit.app s.pt ≫ R.map (L.map (Classical.choose hex)) :=
        a.unit.naturality _
      show Classical.choose hex ≫ a.unit.app Y = Fork.ι s
      rw [h1, hf, e]
    · intro (m : s.pt ⟶ Y) hm
      apply hu
      apply (a.homEquiv s.pt (L.obj Y)).injective
      simp only [Adjunction.homEquiv_unit]
      have h1 : m ≫ a.unit.app Y = a.unit.app s.pt ≫ R.map (L.map m) := a.unit.naturality m
      have hm' : m ≫ a.unit.app Y = Fork.ι s := hm
      rw [← h1, hm', ← e]

end ZetaAux354480

theorem OMA.solution : type_of% @OMA.S_mo_354480.main :=
  fun C _ D _ L R a Y => ZetaAux354480.main_aux C D L R a Y
