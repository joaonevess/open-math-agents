import OMAStatements.S_mo_441060

namespace ZetaAux441060

open OMA.S_mo_441060

theorem preimage_image {X : Type} (R : Setoid X) (U : Set X) :
    Quotient.mk R ⁻¹' (Quotient.mk R '' U) = hit R U := by
  ext x
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, R.symm (Quotient.exact h)⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, Quotient.sound (R.symm h)⟩

theorem qm {X : Type} [TopologicalSpace X] (R : Setoid X) :
    Topology.IsQuotientMap (Quotient.mk R) := isQuotientMap_quotient_mk'

theorem open_iff {X : Type} [TopologicalSpace X] (R : Setoid X) :
    (∀ U : Set X, IsOpen U → IsOpen (hit R U)) ↔ IsOpenMap (Quotient.mk R) := by
  constructor
  · intro h U hU
    rw [← (qm R).isCoinducing.isOpen_preimage, preimage_image]
    exact h U hU
  · intro h U hU
    rw [← preimage_image, (qm R).isCoinducing.isOpen_preimage]
    exact h U hU

theorem closed_iff {X : Type} [TopologicalSpace X] (R : Setoid X) :
    (∀ C : Set X, IsClosed C → IsClosed (hit R C)) ↔ IsClosedMap (Quotient.mk R) := by
  constructor
  · intro h U hU
    rw [← (qm R).isCoinducing.isClosed_preimage, preimage_image]
    exact h U hU
  · intro h U hU
    rw [← preimage_image, (qm R).isCoinducing.isClosed_preimage]
    exact h U hU

theorem t1 {X : Type} [TopologicalSpace X] [T1Space X] (R : Setoid X)
    (h : ∀ C : Set X, IsClosed C → IsClosed (hit R C)) : T1Space (Quotient R) := by
  have hm := (closed_iff R).1 h
  refine ⟨fun q => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have : ({Quotient.mk R x} : Set (Quotient R)) = Quotient.mk R '' {x} := by simp
  rw [this]
  exact hm _ isClosed_singleton

end ZetaAux441060

theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  exact ⟨ZetaAux441060.open_iff R, ZetaAux441060.closed_iff R, fun h => ZetaAux441060.t1 R h⟩
