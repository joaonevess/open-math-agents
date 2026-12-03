import OMAStatements.S_mo_297066

namespace ZetaAux
open Set OMA.S_mo_297066

theorem hU (S : Set Unit) : S = ∅ ∨ S = univ := by
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl h
  · exact Or.inr (eq_univ_of_forall fun u => by rwa [Subsingleton.elim u a])

theorem f11_nonempty (e : P₂) (h : e.Nonempty) : faceOneOne e = univ :=
  eq_univ_of_forall fun u => ⟨h.some, h.some_mem, Subsingleton.elim _ _⟩

theorem f11_empty : faceOneOne ∅ = ∅ := Set.image_empty _

theorem f01_empty : faceZeroOne ∅ = ∅ := sUnion_empty

theorem f01_single : faceZeroOne {univ} = univ := sUnion_singleton _

theorem main_aux : ∃ x y z : P₃,
    faceZeroTwo y = faceOneTwo x ∧
    faceZeroTwo z = faceTwoTwo x ∧
    faceTwoTwo z = faceTwoTwo y ∧
    ¬ ∃ t : P₄, faceZeroThree t = x ∧ faceTwoThree t = y ∧ faceThreeThree t = z := by
  refine ⟨({∅, {univ}} : Set (Set (Set Unit))), ({{∅}, {univ}} : Set (Set (Set Unit))),
    ({univ} : Set (Set (Set Unit))), ?_, ?_, ?_, ?_⟩
  · rw [faceZeroTwo, faceOneTwo, image_insert_eq, image_singleton, f01_empty, f01_single,
      sUnion_insert, sUnion_singleton, singleton_union]
  · rw [faceZeroTwo, sUnion_singleton, faceTwoTwo, image_insert_eq, image_singleton, f11_empty,
      f11_nonempty {univ} (singleton_nonempty _)]
    ext S
    rcases hU S with rfl | rfl <;> simp
  · rw [faceTwoTwo, faceTwoTwo, image_singleton, image_insert_eq, image_singleton,
      f11_nonempty univ ⟨∅, trivial⟩, f11_nonempty {∅} (singleton_nonempty _),
      f11_nonempty {univ} (singleton_nonempty _)]
    simp
  · rintro ⟨t, h0, h2, h3⟩
    have key : ∀ s ∈ t, s = ({∅, {univ}} : Set (Set (Set Unit))) := by
      intro s hs
      have hsub : s ⊆ ({∅, {univ}} : Set (Set (Set Unit))) := by
        rw [← h0]
        exact fun e he => ⟨s, hs, he⟩
      have hz : faceTwoTwo s ∈ (({univ} : Set (Set (Set Unit))) : P₃) := by
        rw [← h3]
        exact ⟨s, hs, rfl⟩
      have hz' : faceTwoTwo s = (univ : P₂) := hz
      apply Subset.antisymm hsub
      intro e he
      rcases he with rfl | he
      · have h1 : (∅ : P₁) ∈ faceTwoTwo s := by rw [hz']; trivial
        obtain ⟨e', he', hee⟩ := h1
        have : e' = ∅ := Set.image_eq_empty.1 hee
        rwa [this] at he'
      · rw [mem_singleton_iff] at he
        subst he
        have h1 : (univ : P₁) ∈ faceTwoTwo s := by rw [hz']; trivial
        obtain ⟨e', he', hee⟩ := h1
        rcases hsub he' with rfl | he'x
        · rw [f11_empty] at hee
          exact absurd hee (Set.empty_ne_univ)
        · rw [mem_singleton_iff] at he'x
          rwa [he'x] at he'
    have hy1 : ({∅} : P₂) ∈ faceTwoThree t := by rw [h2]; simp
    have hy2 : ({univ} : P₂) ∈ faceTwoThree t := by rw [h2]; simp
    obtain ⟨s1, hs1, e1⟩ := hy1
    obtain ⟨s2, hs2, e2⟩ := hy2
    rw [key s1 hs1] at e1
    rw [key s2 hs2] at e2
    have h4 : ({∅} : P₂) = {univ} := e1.symm.trans e2
    have h5 : (∅ : P₁) ∈ ({univ} : P₂) := by rw [← h4]; rfl
    exact Set.empty_ne_univ (mem_singleton_iff.1 h5)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_297066.main := ZetaAux.main_aux
