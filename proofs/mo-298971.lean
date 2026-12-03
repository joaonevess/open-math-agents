import OMAStatements.S_mo_298971

namespace ZetaAux298971

open OMA.S_mo_298971

theorem closedUnder_closure {A : Type*} (f g : Operation A) (S : Set A)
    (hd : Distributes f g) (hg : ClosedUnder g S) : ClosedUnder g (closure f S) := by
  have key : ∀ d j : ℕ, j + d = g.1 → ∀ y : Fin g.1 → A, (∀ i, y i ∈ closure f S) →
      (∀ i : Fin g.1, i.val < j → y i ∈ S) → g.2 y ∈ closure f S := by
    intro d
    induction d with
    | zero =>
      intro j hj y hy hS
      apply Generated.base
      apply hg
      intro i
      exact hS i (by omega)
    | succ d ih =>
      intro j hj y hy hS
      have hj' : j < g.1 := by omega
      let i : Fin g.1 := ⟨j, hj'⟩
      have hyi : y i ∈ closure f S := hy i
      have main : ∀ a : A, Generated f S a → ∀ y : Fin g.1 → A, y i = a →
          (∀ k, y k ∈ closure f S) → (∀ k : Fin g.1, k.val < j → y k ∈ S) →
          g.2 y ∈ closure f S := by
        intro a ha
        induction ha with
        | base hb =>
          intro y hya hy hS
          refine ih (j + 1) (by omega) y hy ?_
          intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
          · exact hS k h
          · have : k = i := Fin.ext h
            rw [this, hya]
            exact hb
        | step x hx ihx =>
          intro y hya hy hS
          have hy' : y = Function.update y i (f.2 x) := by
            rw [← hya]; exact (Function.update_eq_self i y).symm
          rw [hy', hd y i x]
          apply Generated.step
          intro k
          apply ihx k (Function.update y i (x k)) (by simp)
          · intro l
            by_cases hl : l = i
            · subst hl
              simp
              exact hx k
            · simp [hl, hy l]
          · intro l hl
            have hl' : l ≠ i := by
              intro h; rw [h] at hl; simp [i] at hl
            simpa [hl'] using hS l hl
      exact main (y i) hyi y rfl hy hS
  intro y hy
  exact key g.1 0 (by omega) y hy (fun i hi => absurd hi (Nat.not_lt_zero _))

end ZetaAux298971

theorem OMA.solution : type_of% @OMA.S_mo_298971.main := by
  refine ⟨?_, ?_⟩
  · intro A f g S hd hg
    exact ZetaAux298971.closedUnder_closure f g S hd hg
  · intro A fs S hp g hg
    induction fs using List.reverseRecOn with
    | nil => simp at hg
    | append_singleton fs f ih =>
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rcases List.mem_append.mp hg with h | h
      · have hp' := List.pairwise_append.mp hp
        exact ZetaAux298971.closedUnder_closure f g _ (hp'.2.2 g h f (by simp)) (ih hp'.1 h)
      · have : g = f := by simpa using h
        subst this
        intro x hx
        exact OMA.S_mo_298971.Generated.step x hx
