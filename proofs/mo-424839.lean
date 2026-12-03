import OMAStatements.S_mo_424839

namespace ZetaAux

theorem unit_of_pow {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (p : ℕ) (hp : 1 < p)
    (u : Γ) (h0 : u ≠ 0) (h : u ^ p = u) : u = 1 := by
  have hpos : 0 < u := zero_lt_iff.2 h0
  rcases lt_trichotomy u 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_self_of_lt_one₀ hpos h1 (by omega)))
  · exact h1
  · exact absurd h (ne_of_gt (lt_self_pow₀ h1 hp))

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_424839.main := by
  refine ⟨?_, ?_⟩
  · intro K Γ _ _ p _ _ _ v
    constructor
    · intro h x hx
      have h1 := h x
      rw [coe_frobeniusEquiv, frobenius_def, map_pow] at h1
      exact ZetaAux.unit_of_pow p (Fact.out : p.Prime).one_lt _ ((Valuation.ne_zero_iff v).2 hx) h1
    · intro h x
      rw [coe_frobeniusEquiv, frobenius_def, map_pow]
      by_cases hx : x = 0
      · subst hx
        simp [(Fact.out : p.Prime).ne_zero]
      · rw [h x hx]; simp
  · intro h
    obtain ⟨Γ, _, v, ⟨x, hx, hv⟩, _⟩ := h (ZMod 2) (RingEquiv.refl _)
    have h2 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    have : x = 1 := h2 x hx
    subst this
    exact hv (map_one v)
