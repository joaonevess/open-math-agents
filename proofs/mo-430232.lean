import OMAStatements.S_mo_430232

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  intro α G _ _ letter hsurj
  let L : Language α := {w | OMA.S_mo_430232.evalWord letter w = 1}
  have hmemL : ∀ w, w ∈ L ↔ OMA.S_mo_430232.evalWord letter w = 1 := fun w => Iff.rfl
  have hev : ∀ x y, OMA.S_mo_430232.evalWord letter (x ++ y) =
      OMA.S_mo_430232.evalWord letter x * OMA.S_mo_430232.evalWord letter y := by
    intro x y
    simp [OMA.S_mo_430232.evalWord]
  let q : G → Language α := fun g => {y | OMA.S_mo_430232.evalWord letter y = g⁻¹}
  have hmemq : ∀ g y, y ∈ q g ↔ OMA.S_mo_430232.evalWord letter y = g⁻¹ := fun _ _ => Iff.rfl
  have hq : ∀ x, L.leftQuotient x = q (OMA.S_mo_430232.evalWord letter x) := by
    intro x
    ext y
    rw [Language.mem_leftQuotient, hmemL, hmemq, hev, mul_eq_one_iff_inv_eq, eq_comm]
  have hqinj : Function.Injective q := by
    intro g g' h
    obtain ⟨y, hy⟩ := hsurj g⁻¹
    have h1 : y ∈ q g := (hmemq g y).mpr hy
    rw [h, hmemq, hy] at h1
    exact inv_injective h1
  have hrange : Set.range q ⊆ Set.range L.leftQuotient := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := hsurj g
    exact ⟨x, by rw [hq, hx]⟩
  constructor
  · intro hreg
    have hfin := Language.isRegular_iff_finite_range_leftQuotient.mp hreg
    have : Finite (Set.range q) := (hfin.subset hrange).to_subtype
    exact Finite.of_injective (fun g => (⟨q g, g, rfl⟩ : Set.range q))
      (fun a b h => hqinj (congrArg Subtype.val h))
  · intro hG
    refine Language.isRegular_iff_finite_range_leftQuotient.mpr ?_
    refine (Set.finite_range q).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (hq x).symm⟩
