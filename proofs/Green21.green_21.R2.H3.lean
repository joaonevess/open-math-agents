import OMAReductions.R_Green21_green_21_R2

theorem OMA.solution : OMA.R_Green21_green_21_R2.H3 := by
  intro k K hK a ha
  have hfin := hK a ha
  let S : ℕ → Set (ℕ → Fin K) := fun N => {col | ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i, x i ≤ N) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0}
  have hdec : ∀ N, S (N + 1) ⊆ S N := fun N col h x hx hxN =>
    h x hx (fun i => le_trans (hxN i) (Nat.le_succ N))
  have hne : ∀ N, (S N).Nonempty := by
    intro N
    obtain ⟨col, hcol⟩ := hfin N
    exact ⟨col, hcol⟩
  have hcl : ∀ N, IsClosed (S N) := by
    intro N
    have hS : S N = ⋂ x : Fin k → ℕ, (fun col : ℕ → Fin K => fun i => col (x i)) ⁻¹'
        {y : Fin k → Fin K | (∀ i, 0 < x i) → (∀ i, x i ≤ N) → (∀ i j, y i = y j) →
          ∑ i, a i * x i ≠ 0} :=
      Set.ext fun col => by rw [Set.mem_iInter]; exact Iff.rfl
    rw [hS]
    exact isClosed_iInter fun x =>
      (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply (x i))
  obtain ⟨col, hcol⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hdec hne
      (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hcol
  unfold Green21.minColours
  apply Nat.sInf_le
  refine ⟨col, fun x hx hmono => ?_⟩
  exact hcol (∑ i, x i) x hx
    (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)) hmono
