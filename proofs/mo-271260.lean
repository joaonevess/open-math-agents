import OMAStatements.S_mo_271260

theorem ZetaAux.no {r : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) → Prop}
    (hrel : ∀ g x y : Equiv.Perm (Fin 3), r (g * x, y) (x, g * y))
    [A : MulAction (Equiv.Perm (Fin 3)) (Quot r)]
    (h1 : ∀ g x y : Equiv.Perm (Fin 3), g • Quot.mk r (x, y) = Quot.mk r (g * x, y))
    (h2 : ∀ p q : Quot r, ∃! g : Equiv.Perm (Fin 3), g • p = q) : False := by
  have s1 : ∀ (g x y : Equiv.Perm (Fin 3)), Quot.mk r (g * x, y) = Quot.mk r (x, g * y) :=
    fun g x y => Quot.sound (hrel g x y)
  have key : ∀ g h : Equiv.Perm (Fin 3), Quot.mk r (g * h, 1) = Quot.mk r (h * g, 1) := by
    intro g h
    have a1 := s1 g h 1
    have a2 := s1 h 1 g
    have a3 := s1 (h * g) 1 1
    simp only [mul_one] at a1 a2 a3
    rw [a1, a2, ← a3]
  have hact : ∀ k : Equiv.Perm (Fin 3), k • (Quot.mk r (1, 1)) = Quot.mk r (k, 1) := by
    intro k
    have := h1 k 1 1
    simpa using this
  obtain ⟨k, -, hk2⟩ := h2 (Quot.mk r (1, 1))
    (Quot.mk r (((Equiv.swap (0 : Fin 3) 1) * (Equiv.swap 1 2)), 1))
  have e1 := hk2 ((Equiv.swap (0 : Fin 3) 1) * (Equiv.swap 1 2)) (by
    show _ • Quot.mk r (1, 1) = _; rw [hact])
  have e2 := hk2 ((Equiv.swap (1 : Fin 3) 2) * (Equiv.swap 0 1)) (by
    show _ • Quot.mk r (1, 1) = _; rw [hact]; exact key _ _)
  have : (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap 1 2) =
      (Equiv.swap (1 : Fin 3) 2) * (Equiv.swap 0 1) := e1.trans e2.symm
  revert this
  decide

theorem OMA.solution : type_of% @OMA.S_mo_271260.main := by
  intro H
  have tors : ∀ x x' : Equiv.Perm (Fin 3), ∃! g : Equiv.Perm (Fin 3), g • x = x' := fun x x' =>
    ⟨x' * x⁻¹, by simp, fun g hg => by rw [← hg]; simp⟩
  obtain ⟨A, hA1, hA2⟩ := H (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) tors tors
  exact @ZetaAux.no _ (fun g x y => ⟨g, x, y, rfl, rfl⟩) A hA1 hA2
