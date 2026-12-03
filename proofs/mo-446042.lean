import OMAStatements.S_mo_446042

namespace ZetaAux

theorem roots_finite (n : ℕ) (hn : 0 < n) (c : ℂˣ) : {u : ℂˣ | u ^ n = c}.Finite := by
  have h : ((Polynomial.nthRoots n (c : ℂ)).toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have h2 := h.preimage (f := fun u : ℂˣ => (u : ℂ)) (fun a _ b _ hab => Units.ext hab)
  refine h2.subset ?_
  intro u hu
  have hu' : u ^ n = c := hu
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_nthRoots hn, ← Units.val_pow_eq_pow_val, hu']

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_446042.main := by
  intro G _ _ α hα
  refine ⟨?_, ?_⟩
  · have hn : 0 < Fintype.card G := Fintype.card_pos
    have : OMA.S_mo_446042.candidateSet α ⊆
        Set.pi Set.univ (fun g => {u : ℂˣ | u ^ Fintype.card G = ∏ h, α g h}) := by
      intro b hb g _
      exact hb g
    exact (Set.Finite.pi (fun g => ZetaAux.roots_finite _ hn _)).subset this
  · constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_, hb⟩
      intro g
      have h1 : ∏ h, α g h = ∏ h, (b g * b h / b (g * h)) :=
        Finset.prod_congr rfl (fun h _ => hb g h)
      have h2 : ∏ h, b (g * h) = ∏ h, b h :=
        Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
      rw [h1, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, h2]
      simp
    · rintro ⟨b, -, hb⟩
      exact ⟨b, hb⟩
