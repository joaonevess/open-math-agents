import OMAStatements.S_mo_160506

theorem OMA.solution : type_of% @OMA.S_mo_160506.main := by
  intro p _ n χ _ hne w
  constructor
  · intro h
    by_contra hw
    obtain ⟨a, ha⟩ : ∃ a, w a ≠ a := by
      by_contra hcon
      exact hw (Equiv.ext fun a => by_contra fun h' => hcon ⟨a, h'⟩)
    obtain ⟨x, hx⟩ := hne a (w a) (Ne.symm ha)
    classical
    have key := h (fun k => if k = w a then x else 1)
    have e1 : ∏ i, χ i ((fun k => if k = w a then x else 1) (w i)) = χ a x := by
      rw [Finset.prod_eq_single a]
      · simp
      · intro b _ hb
        have : w b ≠ w a := fun h' => hb (w.injective h')
        simp [this]
      · simp
    have e2 : ∏ i, χ i ((fun k => if k = w a then x else 1) i) = χ (w a) x := by
      rw [Finset.prod_eq_single (w a)]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [e1, e2] at key
    apply hx
    rw [key]
    simp
  · intro h t
    subst h
    simp
