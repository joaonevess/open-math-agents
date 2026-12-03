import OMAStatements.S_mo_502111

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_502111.main := by
  refine ⟨?_, ?_⟩
  · intro C D _ _ L R h _ _
    constructor
    · intro hL X
      refine ⟨L.obj X, h.unit.app X, ⟨fun {Z} g1 g2 hg => ?_⟩⟩
      apply L.map_injective
      apply (h.homEquiv Z (L.obj X)).injective
      simpa [Adjunction.homEquiv_unit] using hg
    · intro H
      have hm : ∀ X, Mono (h.unit.app X) := by
        intro X
        obtain ⟨Y, f, hf⟩ := H X
        have hfac : h.unit.app X ≫ R.map ((h.homEquiv X Y).symm f) = f := by
          exact (h.homEquiv_unit (f := (h.homEquiv X Y).symm f)).symm.trans
            ((h.homEquiv X Y).apply_symm_apply f)
        exact mono_of_mono_fac hfac
      exact h.faithful_L_of_mono_unit_app
  · have : IsIso TopCat.adj₂.counit := by
      unfold TopCat.adj₂
      exact inferInstanceAs (IsIso (𝟙 _))
    refine ⟨TopCat.trivial, ⟨TopCat.adj₂⟩, inferInstance, (Adjunction.fullyFaithfulROfIsIsoCounit TopCat.adj₂).full,
      (Adjunction.fullyFaithfulROfIsIsoCounit TopCat.adj₂).faithful, ?_⟩
    intro hfull
    have hs := hfull.map_surjective (X := TopCat.trivial.obj Bool) (Y := TopCat.discrete.obj Bool)
      (TypeCat.ofHom (fun b : Bool => b))
    obtain ⟨g, hg⟩ := hs
    have hid : ∀ x : Bool, g.hom x = x := fun x => by
      have := ConcreteCategory.congr_hom hg x
      exact this
    have hcont : Continuous (fun x : TopCat.trivial.obj Bool => (g.hom x : Bool)) := g.hom.continuous
    have hfun : (fun x : TopCat.trivial.obj Bool => (g.hom x : Bool)) = id := funext hid
    rw [hfun] at hcont
    have ho : IsOpen ((id : Bool → Bool) ⁻¹' ({true} : Set Bool) : Set (TopCat.trivial.obj Bool)) :=
      hcont.isOpen_preimage _ (isOpen_discrete _)
    rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
    · exact (Set.eq_empty_iff_forall_notMem.1 h) true rfl
    · have h2 := Set.eq_univ_iff_forall.1 h false
      exact Bool.false_ne_true h2
