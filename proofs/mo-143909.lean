import OMAStatements.S_mo_143909

namespace ZetaAux

lemma fg_le {G : Type*} [Group G]
    (h : ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) (S : Finset G) :
    ∃ c : G, Subgroup.closure (S : Set G) ≤ Subgroup.zpowers c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a S haS ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, n, m, hd1, hd2⟩ := h a c
    refine ⟨d, ?_⟩
    rw [Subgroup.closure_le]
    intro x hx
    rw [Finset.coe_insert] at hx
    rcases hx with rfl | hx
    · rw [hd1]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers d) _
    · have hxc : x ∈ Subgroup.zpowers c := hc (Subgroup.subset_closure hx)
      have hcd : Subgroup.zpowers c ≤ Subgroup.zpowers d := by
        rw [Subgroup.zpowers_le, hd2]
        exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers d) _
      exact hcd hxc

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_143909.main := by
  intro G _
  classical
  have abel : (∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) →
      ∀ a b : G, a * b = b * a := by
    intro h a b
    obtain ⟨c, n, m, rfl, rfl⟩ := h a b
    exact (Commute.zpow_zpow_self c n m).eq
  refine ⟨abel, ?_, ?_⟩
  · intro h H hH
    obtain ⟨S, rfl⟩ := hH
    obtain ⟨c, hc⟩ := ZetaAux.fg_le h S
    have : IsCyclic (Subgroup.zpowers c) := inferInstance
    exact Subgroup.isCyclic_of_le hc
  · intro h a b
    have hfg : (Subgroup.closure ({a, b} : Set G)).FG := ⟨{a, b}, by simp⟩
    obtain ⟨g, hg⟩ := (h _ hfg).exists_generator
    have ha : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨a, ha⟩)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨b, hb⟩)
    refine ⟨(g : G), n, m, ?_, ?_⟩
    · exact (congrArg Subtype.val hn).symm
    · exact (congrArg Subtype.val hm).symm
