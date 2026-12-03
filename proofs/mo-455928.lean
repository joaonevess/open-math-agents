import OMAStatements.S_mo_455928

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  refine ⟨?_, ?_⟩
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · intro s hl hR
    have hdc : ∑ i : Fin m, OMA.S_mo_455928.leftDeg s i = ∑ j : Fin (k*m), OMA.S_mo_455928.rightDeg s j :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => (i, j) ∈ s)
    have hL : ∑ i : Fin m, OMA.S_mo_455928.leftDeg s i =
        (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card * r := by
      calc ∑ i : Fin m, OMA.S_mo_455928.leftDeg s i
          = ∑ i : Fin m, if 0 < OMA.S_mo_455928.leftDeg s i then r else 0 :=
            Finset.sum_congr rfl (fun i _ => by rcases hl i with h | h <;> simp [h])
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hR' : ∑ j : Fin (k*m), OMA.S_mo_455928.rightDeg s j =
        (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card * r := by
      calc ∑ j : Fin (k*m), OMA.S_mo_455928.rightDeg s j
          = ∑ j : Fin (k*m), if 0 < OMA.S_mo_455928.rightDeg s j then r else 0 :=
            Finset.sum_congr rfl (fun j _ => by rcases hR j with h | h <;> simp [h])
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have heq := Nat.eq_of_mul_eq_mul_right hr (hL.symm.trans (hdc.trans hR'))
    have hle : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card ≤ m := by
      calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
    omega
