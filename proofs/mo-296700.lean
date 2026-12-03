import OMAStatements.S_mo_296700

namespace ZetaAux

open OMA.S_mo_296700

theorem fpp_connected (A : Type) [TopologicalSpace A] (h : FixedPointProperty A) :
    ConnectedSpace A := by
  classical
  have hne : Nonempty A := by
    obtain ⟨x, _⟩ := h id continuous_id
    exact ⟨x⟩
  have hpre : PreconnectedSpace A := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr h1
    have : ∃ b, b ∉ s := by
      by_contra hb
      exact h2 (Set.eq_univ_of_forall fun x => by_contra fun hx => hb ⟨x, hx⟩)
    obtain ⟨b, hb⟩ := this
    have hcont : Continuous (Set.piecewise s (fun _ : A => b) (fun _ : A => a)) := by
      apply Continuous.piecewise
      · intro x hx
        rw [hs.frontier_eq] at hx
        exact absurd hx (Set.notMem_empty x)
      · exact continuous_const
      · exact continuous_const
    obtain ⟨x, hx⟩ := h _ hcont
    by_cases hxs : x ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hxs] at hx
      exact hb (hx ▸ hxs)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hxs] at hx
      exact hxs (hx ▸ ha)
  exact ⟨hne⟩

theorem fpp_inter (A : Type) [TopologicalSpace A]
    (hA : ∀ C : Set A, IsClosed C → C.Nonempty → FixedPointProperty C)
    (C D : Set A) (hC : IsClosed C) (hD : IsClosed D) (hCn : C.Nonempty) (hDn : D.Nonempty) :
    (C ∩ D).Nonempty := by
  by_contra hcon
  have hdis : C ∩ D = ∅ := Set.not_nonempty_iff_eq_empty.mp hcon
  have hE : FixedPointProperty ↥(C ∪ D) :=
    hA (C ∪ D) (hC.union hD) (hCn.mono Set.subset_union_left)
  have : PreconnectedSpace ↥(C ∪ D) := (fpp_connected _ hE).toPreconnectedSpace
  have hpc : IsPreconnected (C ∪ D) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hpc
  have := hpc C D hC hD subset_rfl (by
    rw [hdis]; exact Set.inter_empty _)
  rcases this with h | h
  · obtain ⟨d, hd⟩ := hDn
    have : d ∈ C ∩ D := ⟨h (Or.inr hd), hd⟩
    rw [hdis] at this; exact this
  · obtain ⟨c, hc⟩ := hCn
    have : c ∈ C ∩ D := ⟨hc, h (Or.inl hc)⟩
    rw [hdis] at this; exact this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_296700.main := by
  refine ⟨fun A _ h => ZetaAux.fpp_connected A h, fun A _ hA C D hC hD hCn hDn =>
    ZetaAux.fpp_inter A hA C D hC hD hCn hDn, ?_⟩
  intro A _ _ _ hA
  have : Nonempty {C : Set A // IsClosed C ∧ C.Nonempty} :=
    ⟨⟨Set.univ, isClosed_univ, Set.univ_nonempty⟩⟩
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun C : {C : Set A // IsClosed C ∧ C.Nonempty} => (C : Set A))
  · intro C D
    refine ⟨⟨C.1 ∩ D.1, C.2.1.inter D.2.1, ZetaAux.fpp_inter A hA _ _ C.2.1 D.2.1 C.2.2 D.2.2⟩, ?_, ?_⟩
    · exact Set.inter_subset_left
    · exact Set.inter_subset_right
  · intro C; exact C.2.2
  · intro C; exact C.2.1.isCompact
  · intro C; exact C.2.1
