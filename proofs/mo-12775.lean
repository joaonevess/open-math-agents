import OMAStatements.S_mo_12775

theorem ZetaAux.distinct3 {V : Type} [DecidableEq V] {a b c : V}
    (h : ({a, b, c} : Finset V).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at h <;>
    first
    | (have := Finset.card_le_two (a := a) (b := b); omega)
    | (have := Finset.card_le_two (a := b) (b := a); omega)
    | (have := Finset.card_le_two (a := a) (b := c); omega)

theorem OMA.solution : type_of% @OMA.S_mo_12775.main := by
  intro V _ H hH
  constructor
  · rintro ⟨i, j, k, ⟨l, h1, h2, h3⟩, h4⟩
    have c1 := ZetaAux.distinct3 (hH _ h1)
    have c2 := ZetaAux.distinct3 (hH _ h2)
    have c4 := ZetaAux.distinct3 (hH _ h4)
    refine ⟨i, j, k, l, c4.1, c4.2.1, c1.2.1, c4.2.2, c1.2.2, c2.2.2.symm, h4, h1, ?_, ?_⟩
    · have e : ({i, k, l} : Finset V) = {l, k, i} := by ext x; simp; tauto
      unfold OMA.S_mo_12775.Adj; rw [e]; exact h3
    · have e : ({j, k, l} : Finset V) = {j, l, k} := by ext x; simp; tauto
      unfold OMA.S_mo_12775.Adj; rw [e]; exact h2
  · rintro ⟨a, b, c, d, -, -, -, -, -, -, h1, h2, h3, h4⟩
    refine ⟨a, b, c, ⟨d, h2, ?_, ?_⟩, h1⟩
    · have e : ({b, d, c} : Finset V) = {b, c, d} := by ext x; simp; tauto
      unfold OMA.S_mo_12775.Adj; rw [e]; exact h4
    · have e : ({d, c, a} : Finset V) = {a, c, d} := by ext x; simp; tauto
      unfold OMA.S_mo_12775.Adj; rw [e]; exact h3
