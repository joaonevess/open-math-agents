import OMAStatements.S_mo_368471

open scoped ENNReal NNReal

namespace ZetaAux

theorem sol : ∀ (p : ℝ) (hp : 1 ≤ p),
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ∀ (A B : lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p) →L[ℂ]
        lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p)),
      (∀ i j : ℕ, ∃ a : ℝ,
        (A (lp.single (ENNReal.ofReal p) j 1)) i = (a : ℂ) ∧
        (B (lp.single (ENNReal.ofReal p) i 1)) j = (a : ℂ)) →
      spectralRadius ℂ (B * A) ≤ ((‖B‖₊ * ‖A‖₊ : ℝ≥0) : ℝ≥0∞) := by
  intro p hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  intro A B _
  have : Nontrivial (lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p)) := by
    refine ⟨⟨lp.single (ENNReal.ofReal p) 0 1, 0, ?_⟩⟩
    intro h
    have := congrArg (fun u : lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p) => u 0) h
    simp at this
  calc spectralRadius ℂ (B * A) ≤ ‖B * A‖₊ := spectrum.spectralRadius_le_nnnorm _
    _ ≤ ((‖B‖₊ * ‖A‖₊ : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast nnnorm_mul_le B A

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_368471.main := ZetaAux.sol
