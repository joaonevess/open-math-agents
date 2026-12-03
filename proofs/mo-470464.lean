import OMAStatements.S_mo_470464

namespace ZetaAux

open OMA.S_mo_470464

lemma inv_step (u v : Unit → Multiplicative ℤ) (h : cohomRel u v) :
    (3 ∣ Multiplicative.toAdd (u ()) ↔ 3 ∣ Multiplicative.toAdd (v ())) := by
  obtain ⟨x, φ, h1, h2⟩ := h
  have e1 : u () = φ () := h1 ()
  have e2 : v () = φ () * φ () := h2 ()
  rw [e2, e1, toAdd_mul]
  omega

lemma inv_eqv (u v : Unit → Multiplicative ℤ) (h : cohomEqv u v) :
    (3 ∣ Multiplicative.toAdd (u ()) ↔ 3 ∣ Multiplicative.toAdd (v ())) := by
  induction h with
  | rel a b hab => exact inv_step a b hab
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_470464.main := by
  refine ⟨Unit, Multiplicative ℤ, Multiplicative ℤ, inferInstance, inferInstance, inferInstance,
    id, fun a => Multiplicative.ofAdd (-1 : ℤ) * a, fun _ => Multiplicative.ofAdd (3 : ℤ), ?_, ?_⟩
  · apply Relation.EqvGen.rel
    refine ⟨Multiplicative.ofAdd (1 : ℤ), fun y => Multiplicative.ofAdd (-1 : ℤ) * y, ?_, ?_⟩
    · intro a
      show a = Multiplicative.ofAdd (-1 : ℤ) * (Multiplicative.ofAdd (1 : ℤ) * a)
      rw [← mul_assoc, ← ofAdd_add]
      simp
    · intro a
      show Multiplicative.ofAdd (-1 : ℤ) * a = (Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd (1 : ℤ)) * (Multiplicative.ofAdd (-1 : ℤ) * a)
      rw [← ofAdd_add]
      simp
  · intro h
    have := ZetaAux.inv_eqv _ _ h
    simp at this
