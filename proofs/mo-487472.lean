import OMAStatements.S_mo_487472

theorem OMA.solution : type_of% @OMA.S_mo_487472.main := by
  intro p _ d n c
  have key : ∀ x0 : ZMod p, x0 ∈ OMA.S_mo_487472.S p d n c ↔ ∀ i, x0 = -c i → c i ^ 2 = d := by
    intro x0
    constructor
    · rintro ⟨x, hx⟩ i hi
      have h1 := hx i
      subst hi
      linear_combination h1
    · intro h
      refine ⟨fun i => (d + c i * x0) / (x0 + c i), fun i => ?_⟩
      by_cases hi : x0 + c i = 0
      · have h1 : x0 = - c i := by linear_combination hi
        have h2 := h i h1
        simp only [hi, div_zero]
        linear_combination (-(c i)) * h1 + h2
      · field_simp
        ring
  have hR : ∀ x : ZMod p, x ∈ OMA.S_mo_487472.R p d ↔ x ^ 2 = d := fun x => Iff.rfl
  constructor
  · intro hSR y hy
    have hy' : y ∉ OMA.S_mo_487472.S p d n c := by rw [hSR]; exact hy
    rw [key] at hy'
    push_neg at hy'
    exact hy'
  · intro h
    ext x0
    rw [key, hR]
    constructor
    · intro hx
      by_contra hnot
      obtain ⟨i, hi, hne⟩ := h x0 (by rwa [hR])
      exact hne (hx i hi)
    · intro hx i hi
      subst hi
      rw [← hx]
      ring
