import OMAStatements.S_mo_361197

theorem OMA.solution : type_of% @OMA.S_mo_361197.main := by
  intro L R _ _ E w p q
  have hcost : ∀ M : L ≃ R, OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M =
      OMA.S_mo_361197.cost w M - (∑ l, p l) - (∑ r, q r) := by
    intro M
    unfold OMA.S_mo_361197.cost OMA.S_mo_361197.reduced
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have : ∑ l, q (M l) = ∑ r, q r := Equiv.sum_comp M q
    rw [this]
  refine ⟨hcost, ?_⟩
  rintro hnn ⟨M₀, hM₀, hz⟩ M hM
  have hnonneg : ∀ N : L ≃ R, OMA.S_mo_361197.allowed E N →
      0 ≤ OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) N := by
    intro N hN
    exact Finset.sum_nonneg (fun l _ => hnn l (N l) (hN l))
  have hc0 : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M₀ = 0 :=
    Finset.sum_eq_zero (fun l _ => hz l)
  constructor
  · intro hopt l
    have h1 := hopt M₀ hM₀
    have c1 := hcost M
    have c2 := hcost M₀
    have hle : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M ≤ 0 := by linarith
    have h0 : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M = 0 :=
      le_antisymm hle (hnonneg M hM)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => hnn l (M l) (hM l))).1 h0 l (Finset.mem_univ l)
  · intro hz' N hN
    have hcM : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M = 0 :=
      Finset.sum_eq_zero (fun l _ => hz' l)
    have := hnonneg N hN
    have c1 := hcost M
    have c2 := hcost N
    linarith
