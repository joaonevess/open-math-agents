import OMAStatements.S_mo_507075

def ZetaAux.Ind : Type := Fin 2

instance : TopologicalSpace ZetaAux.Ind := ⊤

theorem ZetaAux.part2 :
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → (∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) →
      (∀ y : Y, (f ⁻¹' {y}).Finite) →
      Nonempty (Quotient (Setoid.ker f) ≃ₜ Set.range f)) := by
  intro H
  let f : Fin 2 → ZetaAux.Ind := fun x => x
  obtain ⟨e⟩ := H (Fin 2) ZetaAux.Ind f continuous_of_discreteTopology
    (fun K _ => (Set.toFinite _).isCompact) (fun y => Set.toFinite _)
  let q0 : Quotient (Setoid.ker f) := e.symm ⟨f 0, ⟨0, rfl⟩⟩
  have h1 : IsOpen ({q0} : Set (Quotient (Setoid.ker f))) :=
    (isQuotientMap_quotient_mk' (s := Setoid.ker f)).isOpen_preimage.1 (isOpen_discrete _)
  have h2 : IsOpen (e '' {q0}) := e.isOpenMap _ h1
  rw [Set.image_singleton] at h2
  obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.1 h2
  rcases TopologicalSpace.isOpen_top_iff _ |>.1 ht with rfl | rfl
  · have : e q0 ∈ (Subtype.val ⁻¹' (∅ : Set ZetaAux.Ind) : Set (Set.range f)) := by
      rw [hpre]; exact rfl
    exact this
  · have hmem : ∀ p : Set.range f, p = e q0 := fun p => by
      have : p ∈ (Subtype.val ⁻¹' (Set.univ : Set ZetaAux.Ind) : Set (Set.range f)) := trivial
      rw [hpre] at this
      exact this
    have a := hmem ⟨f 0, ⟨0, rfl⟩⟩
    have b := hmem ⟨f 1, ⟨1, rfl⟩⟩
    have := a.trans b.symm
    have h01 : (0 : Fin 2) = 1 := congrArg Subtype.val this
    exact absurd h01 (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_507075.main := by
  refine ⟨?_, ZetaAux.part2⟩
  intro X Y _ _ f hf hp _
  exact ⟨Homeomorph.quotientKerEquivRange (hp.isClosedMap.isStrictMap hf)⟩
