import OMAStatements.S_mo_231256

namespace ZetaAux

theorem aux (S : Type) [Ring S] [IsDomain S]
    (H : ∀ a : S, a ≠ 0 → ¬ IsUnit a → {I : Ideal S | I.IsMaximal ∧ a ∉ I}.Finite)
    (hinf : {I : Ideal S | I.IsMaximal}.Infinite) :
    {I : Ideal S | I.IsMaximal}.Finite := by
  -- Step A
  have stepA : ∀ a : S, a ≠ 0 → ¬ IsUnit a → ∀ x : S, 1 + x * a = 0 ∨ IsUnit (1 + x * a) := by
    intro a ha0 ha x
    by_contra hcon
    push Not at hcon
    obtain ⟨hc0, hcu⟩ := hcon
    have h1 := H a ha0 ha
    have h2 := H _ hc0 hcu
    obtain ⟨I, hI, hIn⟩ := (hinf.sdiff (h1.union h2)).nonempty
    have haI : a ∈ I := by
      by_contra h
      exact hIn (Or.inl ⟨hI, h⟩)
    have hcI : 1 + x * a ∈ I := by
      by_contra h
      exact hIn (Or.inr ⟨hI, h⟩)
    have : (1 : S) ∈ I := by
      have := I.sub_mem hcI (I.mul_mem_left x haI)
      simpa using this
    exact hI.ne_top ((Ideal.eq_top_iff_one I).2 this)
  have key : ∀ I : Ideal S, I.IsMaximal → ∀ a : S, ¬ IsUnit a → a ∈ I := by
    intro I hI a ha
    by_contra haI
    have ha0 : a ≠ 0 := by
      intro h; subst h; exact haI I.zero_mem
    have hlt : I < I ⊔ Ideal.span {a} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro h
      apply haI
      rw [h]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self a)
    have htop := hI.out.2 _ hlt
    have h1 : (1 : S) ∈ I ⊔ Ideal.span {a} := by rw [htop]; trivial
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hy' : 1 + (-x) * a ∈ I := by
      have : y = 1 + (-x) * a := by
        rw [neg_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq]
        exact hyz
      rw [← this]; exact hy
    rcases stepA a ha0 ha (-x) with h0 | hu
    · have hxa : x * a = 1 := by
        rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h0
        exact h0.symm
      apply ha
      have hax : a * x = 1 := by
        have : (a * x - 1) * a = 0 := by
          rw [sub_mul, mul_assoc, hxa, mul_one, one_mul, sub_self]
        rcases mul_eq_zero.1 this with h | h
        · exact sub_eq_zero.1 h
        · exact absurd h ha0
      exact ⟨⟨a, x, hax, hxa⟩, rfl⟩
    · exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hy' hu)
  apply Set.Subsingleton.finite
  intro I hI J hJ
  have hsub : ∀ I J : Ideal S, I.IsMaximal → J.IsMaximal → I ≤ J := by
    intro I J hI hJ a ha
    by_cases hu : IsUnit a
    · exact absurd (Ideal.eq_top_of_isUnit_mem I ha hu) hI.ne_top
    · exact key J hJ a hu
  exact le_antisymm (hsub I J hI hJ) (hsub J I hJ hI)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_231256.main := by
  intro R _ _ _ _
  constructor
  · intro H
    by_cases hinf : {I : Ideal Rᵐᵒᵖ | I.IsMaximal}.Infinite
    · exact ZetaAux.aux Rᵐᵒᵖ H hinf
    · exact Set.not_infinite.1 hinf
  · intro H a _ _
    exact H.subset (fun I hI => hI.1)
