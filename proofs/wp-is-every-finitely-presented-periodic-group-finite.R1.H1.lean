import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1


namespace A5PG

lemma fin_zero (s : Set (FreeGroup (Fin 0))) : Finite (PresentedGroup s) := by
  have h := PresentedGroup.closure_range_of s
  rw [Set.range_eq_empty, Subgroup.closure_empty] at h
  have hx : ∀ x : PresentedGroup s, x = 1 := fun x => by
    have : x ∈ (⊤ : Subgroup (PresentedGroup s)) := Subgroup.mem_top x
    rw [← h] at this
    simpa using this
  haveI : Subsingleton (PresentedGroup s) := ⟨fun a b => by rw [hx a, hx b]⟩
  exact Finite.of_subsingleton

lemma fin_one (s : Set (FreeGroup (Fin 1))) (ht : IsMulTorsion (PresentedGroup s)) :
    Finite (PresentedGroup s) := by
  have hz : Subgroup.zpowers (PresentedGroup.of (0 : Fin 1) : PresentedGroup s) = ⊤ := by
    rw [Subgroup.zpowers_eq_closure, ← PresentedGroup.closure_range_of s]
    congr 1
    ext x
    constructor
    · rintro rfl
      exact ⟨0, rfl⟩
    · rintro ⟨i, rfl⟩
      rw [Fin.fin_one_eq_zero i]
      rfl
  have hf := (ht (PresentedGroup.of (0 : Fin 1) : PresentedGroup s)).finite_zpowers
  rw [hz, Subgroup.coe_top] at hf
  exact Set.finite_univ_iff.mp hf

end A5PG

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro h2 n s hs htor
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact A5PG.fin_zero s
    · exact A5PG.fin_one s htor
  · let R : Finset (FreeGroup (Fin n)) := insert 1 hs.toFinset
    have hR : (R : Set (FreeGroup (Fin n))) = insert 1 s := by simp [R]
    have heq : Subgroup.normalClosure (insert 1 s) = Subgroup.normalClosure s := by
      apply le_antisymm
      · apply Subgroup.normalClosure_le_normal
        intro x hx
        rcases hx with rfl | hx
        · exact one_mem _
        · exact Subgroup.subset_normalClosure hx
      · exact Subgroup.normalClosure_mono (Set.subset_insert _ _)
    have e : PresentedGroup s ≃* PresentedGroup (R : Set (FreeGroup (Fin n))) := by
      rw [hR]
      exact QuotientGroup.quotientMulEquivOfEq heq.symm
    have htR : IsMulTorsion (PresentedGroup (R : Set (FreeGroup (Fin n)))) :=
      IsMulTorsion.of_surjective (f := e.toMonoidHom) e.surjective htor
    have hfin := h2 n R hn ⟨1, Finset.mem_insert_self _ _⟩ htR
    exact Finite.of_equiv _ e.symm.toEquiv
