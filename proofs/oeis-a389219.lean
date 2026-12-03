import OMAStatements.S_oeis_a389219

namespace ZetaAux

theorem divisorSum_split (n : ℕ) (P : ℕ → Prop) :
    OMA.S_oeis_a389219.divisorSum n P + OMA.S_oeis_a389219.divisorSum n (fun d => ¬ P d)
      = ∑ d ∈ n.divisors, d := by
  classical
  unfold OMA.S_oeis_a389219.divisorSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : P d <;> simp [hd]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a389219.main := by
  intro h n hn
  obtain ⟨hE, hσ⟩ := hn
  refine ⟨hE, ?_⟩
  have h1 := h n hE
  unfold OMA.S_oeis_a389219.a388986 at h1
  have s1 := ZetaAux.divisorSum_split n (OMA.S_oeis_a389219.unitary n)
  have s2 := ZetaAux.divisorSum_split n Squarefree
  omega
