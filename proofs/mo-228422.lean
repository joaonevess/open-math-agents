import OMAStatements.S_mo_228422

namespace ZetaAux228

lemma unit_sq (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

lemma zpow_unit_twice (c : Circle) (u : ℤˣ) : (c ^ (u : ℤ)) ^ (u : ℤ) = c := by
  rw [← zpow_mul, unit_sq, zpow_one]

end ZetaAux228

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  constructor
  · rintro ⟨h1, hc, hl⟩
    refine ⟨{ toFun := fun g => χ g ^ (α g : ℤ), map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
    · simp [h1]
    · intro g h
      simp only [map_mul, Units.val_mul]
      rw [hl g h, mul_zpow, ← zpow_mul, ← zpow_mul]
      have e1 : (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) := by
        have := ZetaAux228.unit_sq (α h)
        calc (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) * ((α h : ℤ) * (α h : ℤ)) := by ring
          _ = (α g : ℤ) := by rw [this, mul_one]
      have e2 : (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α h : ℤ) := by
        have := ZetaAux228.unit_sq (α g)
        calc (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = ((α g : ℤ) * (α g : ℤ)) * (α h : ℤ) := by ring
          _ = (α h : ℤ) := by rw [this, one_mul]
      rw [e1, e2]
    · intro g
      exact (ZetaAux228.zpow_unit_twice (χ g) (α g)).symm
    · intro ρ hρ
      ext g
      simp [hρ g, ZetaAux228.zpow_unit_twice]
  · rintro ⟨ρ, hρ, -⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ 1]; simp
    · intro g h
      rw [hρ (g * h), hρ (h * g)]
      simp only [map_mul]
      rw [mul_comm (α g) (α h), mul_comm (ρ g) (ρ h)]
    · intro g h
      rw [hρ (g * h), hρ g, hρ h, map_mul, map_mul, Units.val_mul, mul_zpow, ← zpow_mul, ← zpow_mul,
        mul_comm (α h : ℤ) (α g : ℤ)]
