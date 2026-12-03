import OMAStatements.S_mo_40583

namespace ZetaAux
open OMA.S_mo_40583

theorem ncard_eq (d n N₁ N₂ : ℕ) : (Sol d n N₁ N₂).ncard =
    (Finset.univ.filter (fun s : Sym (Cell d) n =>
      ∑ c, c.val.1.val * (s : Multiset (Cell d)).count c = N₁ ∧
      ∑ c, c.val.2.val * (s : Multiset (Cell d)).count c = N₂)).card := by
  have h : Sol d n N₁ N₂ = (fun (s : Sym (Cell d) n) (c : Cell d) => (s : Multiset (Cell d)).count c) ''
      ↑(Finset.univ.filter (fun s : Sym (Cell d) n =>
      ∑ c, c.val.1.val * (s : Multiset (Cell d)).count c = N₁ ∧
      ∑ c, c.val.2.val * (s : Multiset (Cell d)).count c = N₂)) := by
    ext α
    simp only [Sol, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨s, hs⟩ : ∃ s : Sym (Cell d) n,
          Sym.equivNatSumOfFintype (Cell d) n s = ⟨α, h3⟩ :=
        ⟨_, Equiv.apply_symm_apply _ _⟩
      have key : ∀ c, (s : Multiset (Cell d)).count c = α c :=
        fun c => congrArg (fun P : {P : Cell d → ℕ // ∑ i, P i = n} => P.1 c) hs
      refine ⟨s, ⟨?_, ?_⟩, funext key⟩
      · simpa [key] using h1
      · simpa [key] using h2
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2, (Sym.equivNatSumOfFintype (Cell d) n s).2⟩
  rw [h, Set.ncard_image_of_injective _ ?_, Set.ncard_coe_finset]
  intro s t hst
  apply (Sym.equivNatSumOfFintype (Cell d) n).injective
  apply Subtype.ext
  funext c
  simpa using congrFun hst c

theorem sol : ¬ ∀ d n N₁ N₂ : ℕ, omega d n N₁ N₂ = omega n d N₁ N₂ := by
  intro h
  have := h 2 3 2 2
  simp only [omega, ncard_eq] at this
  revert this
  decide +kernel

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_40583.main := ZetaAux.sol
