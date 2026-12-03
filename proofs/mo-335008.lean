import OMAStatements.S_mo_335008

namespace ZetaAux

open OMA.S_mo_335008

def D0 : Diagram where
  stage i := if (ofLex i).1 = 0 then {false} else Set.univ
  pointed i := by
    split_ifs <;> simp
  inclusion := by
    intro i j hij
    have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rw [Prod.Lex.le_iff] at hij
    show (if (ofLex i).1 = 0 then ({false} : Set Bool) else Set.univ) ⊆
      (if (ofLex j).1 = 0 then ({false} : Set Bool) else Set.univ)
    rcases h2 (ofLex i).1 with h1 | h1
    · rcases h2 (ofLex j).1 with h3 | h3
      · simp [h1, h3]
      · simp [h1, h3]
    · rcases h2 (ofLex j).1 with h3 | h3
      · exfalso
        rcases hij with h | h
        · rw [h1, h3] at h; exact absurd h (by decide)
        · rw [h1, h3] at h; exact absurd h.1 (by decide)
      · simp [h1, h3]
  factorsAtSuccessor i := by
    dsimp only [next]
    exact Set.Subset.refl _

end ZetaAux

open OMA.S_mo_335008 in
theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  refine ⟨ZetaAux.D0, fun hsurj => ?_⟩
  obtain ⟨x, hx⟩ := hsurj (Quot.mk _ ⟨toLex (1, 0), ⟨true, by simp [ZetaAux.D0]⟩⟩)
  let g : Quot (Transition ZetaAux.D0) → Bool := Quot.lift (fun v => v.2.val) (fun _ _ h => h.2)
  have h1 := congrArg g hx
  have h2 : x.val = false := by
    have := x.2
    simpa [ZetaAux.D0, first] using this
  simp [g, componentAtFirst, h2] at h1
