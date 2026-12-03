import OMAStatements.S_mo_72584

namespace ZetaAux

open OMA.S_mo_72584

theorem key {A : Type*} [CommRing A] [Algebra ℝ A] (P Q : HamiltonianMap A)
    (hP : IsPoisson P) (hQ : IsPoisson Q) (hPQ : IsPoisson (P + Q)) (f g h : A) :
    tensorLieDerivative (Q f) P g h = -tensorLieDerivative (P f) Q g h ∧
    ⁅Q f, P g⁆ h = P (Q f g) h + tensorLieDerivative (Q f) P g h ∧
    ⁅Q f, P g⁆ h = -Q (P g f) h - tensorLieDerivative (P g) Q f h := by
  have e : ⁅P f + Q f, P g + Q g⁆ = P (P f g + Q f g) + Q (P f g + Q f g) := by
    have := hPQ.2 f g
    simpa [LinearMap.add_apply] using this
  rw [add_lie, lie_add, lie_add, hP.2, hQ.2, map_add, map_add] at e
  have e2 : ⁅P f, Q g⁆ + ⁅Q f, P g⁆ = P (Q f g) + Q (P f g) := by
    calc ⁅P f, Q g⁆ + ⁅Q f, P g⁆
        = (P (P f g) + ⁅P f, Q g⁆ + (⁅Q f, P g⁆ + Q (Q f g))) - P (P f g) - Q (Q f g) := by abel
      _ = (P (P f g) + P (Q f g) + (Q (P f g) + Q (Q f g))) - P (P f g) - Q (Q f g) := by rw [e]
      _ = P (Q f g) + Q (P f g) := by abel
  have hc := congrArg (fun D : Derivation ℝ A A => D h) e2
  simp only [Derivation.add_apply, Derivation.commutator_apply] at hc
  refine ⟨?_, ?_, ?_⟩
  · simp only [tensorLieDerivative]
    linear_combination hc
  · simp only [tensorLieDerivative, Derivation.commutator_apply]
    ring
  · simp only [tensorLieDerivative, Derivation.commutator_apply]
    ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_72584.main := by
  intro E _ _ _ G _ _ _ _ _ _ P Q hP hQ hPQ f g h
  exact ZetaAux.key P Q hP hQ hPQ f g h
