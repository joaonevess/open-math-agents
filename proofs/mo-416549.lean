import OMAStatements.S_mo_416549

namespace ZetaAux

open Topology

lemma key (y : OnePoint ℕ) : IsOpen ({y} : Set (OnePoint ℕ)) ↔ y ≠ OnePoint.infty := by
  induction y using OnePoint.rec with
  | infty =>
    simp only [ne_eq, not_true_eq_false, iff_false]
    intro h
    rw [OnePoint.isOpen_iff_of_mem (by simp)] at h
    have h2 := h.2
    rw [show ((↑) : ℕ → OnePoint ℕ) ⁻¹' ({OnePoint.infty} : Set (OnePoint ℕ)) = ∅ from
      OnePoint.coe_preimage_infty] at h2
    simp at h2
    exact (noncompact_univ ℕ) h2
  | coe n =>
    simp only [ne_eq]
    have h1 : ((↑n : OnePoint ℕ)) ≠ OnePoint.infty := OnePoint.coe_ne_infty n
    simp only [h1, not_false_eq_true, iff_true]
    have : ({(↑n : OnePoint ℕ)} : Set (OnePoint ℕ)) = ((↑) : ℕ → OnePoint ℕ) '' {n} := by simp
    rw [this]
    exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_416549.main := by
  intro X _ _ _ _ _
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm OnePoint.infty, fun x => ?_⟩
    have h1 : IsOpen ({x} : Set X) ↔ IsOpen ({e x} : Set (OnePoint ℕ)) := by
      rw [← e.isOpen_image, Set.image_singleton]
    rw [h1, ZetaAux.key]
    constructor
    · intro h hx
      apply h
      rw [hx]; simp
    · intro h hx
      apply h
      rw [← e.apply_symm_apply OnePoint.infty] at hx
      exact e.injective hx
  · rintro ⟨p, hp⟩
    have hinf : Infinite (({p}ᶜ : Set X)) := (Set.finite_singleton p).infinite_compl.to_subtype
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ({p}ᶜ : Set X))
    let f : ℕ → X := fun n => (e n).val
    have hfne : ∀ n, f n ≠ p := fun n => (e n).2
    have hfi : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
    have hrange : Set.range f = {p}ᶜ := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact hfne n
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp [f]⟩
    have hopen : IsOpenMap f := by
      intro s _
      have : f '' s = ⋃ n ∈ s, {f n} := by ext; simp [eq_comm]
      rw [this]
      exact isOpen_biUnion (fun n _ => (hp (f n)).2 (hfne n))
    have hemb : Topology.IsEmbedding f :=
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology hfi hopen).isEmbedding
    exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq p f hemb hrange).symm⟩
