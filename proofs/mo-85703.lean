import OMAStatements.S_mo_85703

namespace ZetaAux

theorem step {α : Type*} [DecidableEq α] (s : List α) (hs : s.Nodup) (i : ℕ)
    (hi : i < s.length) (G : Finset α) :
    (G \ (s.take (i + 1)).toFinset).card + (if s[i] ∈ G then 1 else 0) =
      (G \ (s.take i).toFinset).card := by
  have hnot : s[i] ∉ (s.take i).toFinset := by
    intro h
    rw [List.mem_toFinset, List.mem_iff_getElem] at h
    obtain ⟨j, hj, hji⟩ := h
    rw [List.getElem_take] at hji
    have hj' : j < i := by
      have h3 : j < i ∧ j < s.length := by simpa [List.length_take] using hj
      exact h3.1
    have := (hs.getElem_inj_iff).1 hji
    omega
  have hset : G \ (s.take (i + 1)).toFinset = (G \ (s.take i).toFinset).erase s[i] := by
    rw [List.take_succ_eq_append_getElem hi]
    ext x
    simp only [Finset.mem_sdiff, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_erase, ne_eq]
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at *
    tauto
  rw [hset]
  by_cases h : s[i] ∈ G
  · have hm : s[i] ∈ G \ (s.take i).toFinset := Finset.mem_sdiff.2 ⟨h, hnot⟩
    rw [if_pos h]
    exact Finset.card_erase_add_one hm
  · rw [if_neg h, Finset.erase_eq_of_notMem]
    · rfl
    · intro hm
      exact h (Finset.mem_sdiff.1 hm).1

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_85703.main := by
  intro N m k S Gce _ _
  refine ⟨(Finset.univ : Finset (OMA.S_mo_85703.Edge N)).toList, Finset.nodup_toList _, ?_, ?_⟩
  · ext x; simp
  · intro G _ hcnt
    ext e
    have he : e ∈ (Finset.univ : Finset (OMA.S_mo_85703.Edge N)).toList := by simp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have h1 := ZetaAux.step _ (Finset.nodup_toList _) i hi G
    have h2 := ZetaAux.step _ (Finset.nodup_toList _) i hi Gce
    have c0 := hcnt i
    have c1 := hcnt (i + 1)
    unfold OMA.S_mo_85703.redCountAfter at c0 c1
    by_cases hG : (Finset.univ : Finset (OMA.S_mo_85703.Edge N)).toList[i] ∈ G <;>
    by_cases hC : (Finset.univ : Finset (OMA.S_mo_85703.Edge N)).toList[i] ∈ Gce <;>
    simp only [hG, hC, if_true, if_false] at h1 h2 <;> simp only [hG, hC] <;> omega
