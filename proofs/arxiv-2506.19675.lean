import OMAStatements.S_arxiv_2506_19675

open OMA.S_arxiv_2506_19675

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_19675.main := by
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  have hdiv : Nat.divisors (Fintype.card (Equiv.Perm (Fin 4))) = {1, 2, 3, 4, 6, 8, 12, 24} := by
    rw [hcard]; decide
  have c1 : (frobeniusSet (Equiv.Perm (Fin 4)) 1).card = 1 := by decide
  have c2 : (frobeniusSet (Equiv.Perm (Fin 4)) 2).card = 10 := by decide
  have c3 : (frobeniusSet (Equiv.Perm (Fin 4)) 3).card = 9 := by decide
  have c4 : (frobeniusSet (Equiv.Perm (Fin 4)) 4).card = 16 := by decide
  have c6 : (frobeniusSet (Equiv.Perm (Fin 4)) 6).card = 18 := by decide
  have c8 : (frobeniusSet (Equiv.Perm (Fin 4)) 8).card = 16 := by decide
  have c12 : (frobeniusSet (Equiv.Perm (Fin 4)) 12).card = 24 := by decide
  have c24 : (frobeniusSet (Equiv.Perm (Fin 4)) 24).card = 24 := by decide
  have hB : globalBreadth (Equiv.Perm (Fin 4)) = 5 := by
    apply le_antisymm
    · unfold globalBreadth
      apply Finset.sup'_le
      intro k hk
      rw [hdiv] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [localBreadth, c1, c2, c3, c4, c6, c8, c12, c24] <;> norm_num
    · unfold globalBreadth
      have hk : 2 ∈ Nat.divisors (Fintype.card (Equiv.Perm (Fin 4))) := by
        rw [hdiv]; simp
      refine le_trans ?_ (Finset.le_sup' (localBreadth (Equiv.Perm (Fin 4))) hk)
      simp [localBreadth, c2]
      norm_num
  refine ⟨hB, ?_⟩
  unfold InClassH
  rw [hB, hcard]
  norm_num

