import OMAStatements.S_mo_269334


namespace ZA269334
open OMA.S_mo_269334 Finset

lemma induced_eq_biUnion {m n N : ℕ} (left : Fin m → Finset (Fin N))
    (right : Fin n → Finset (Fin N)) :
    induced left right = univ.biUnion fun i : Fin N =>
      (univ.filter fun u : Fin m => i ∈ left u) ×ˢ (univ.filter fun v : Fin n => i ∈ right v) := by
  ext ⟨u, v⟩
  simp only [induced, mem_filter, mem_univ, true_and, mem_biUnion, mem_product]
  constructor
  · rintro ⟨i, hi⟩
    rw [mem_inter] at hi
    exact ⟨i, hi.1, hi.2⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, mem_inter.mpr ⟨h1, h2⟩⟩

lemma biUnion_eq_induced {m n N : ℕ} (A : Fin N → Finset (Fin m)) (B : Fin N → Finset (Fin n)) :
    (univ.biUnion fun i : Fin N => A i ×ˢ B i) =
      induced (fun u : Fin m => univ.filter fun i : Fin N => u ∈ A i)
        (fun v : Fin n => univ.filter fun i : Fin N => v ∈ B i) := by
  ext ⟨u, v⟩
  simp only [induced, mem_filter, mem_univ, true_and, mem_biUnion, mem_product]
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, mem_inter.mpr ⟨by simpa using h1, by simpa using h2⟩⟩
  · rintro ⟨i, hi⟩
    rw [mem_inter] at hi
    exact ⟨i, by simpa using hi.1, by simpa using hi.2⟩

end ZA269334

open ZA269334 OMA.S_mo_269334 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_269334.main := by
  intro m n N E k
  constructor
  · intro h
    unfold minimumAdded at h
    rcases Finset.eq_empty_or_nonempty
      (univ.filter fun labels : (Fin m → Finset (Fin N)) × (Fin n → Finset (Fin N)) =>
        E ⊆ induced labels.1 labels.2) with he | hne
    · rw [he, Finset.inf_empty] at h
      exact absurd h (by simp)
    · obtain ⟨l, hl, hl'⟩ := Finset.exists_mem_eq_inf _ hne
        (fun labels : (Fin m → Finset (Fin N)) × (Fin n → Finset (Fin N)) =>
          (((induced labels.1 labels.2 \ E).card : ℕ) : WithTop ℕ))
      rw [hl'] at h
      have hcard : (induced l.1 l.2 \ E).card ≤ k := by exact_mod_cast h
      have hE : E ⊆ induced l.1 l.2 := (mem_filter.mp hl).2
      refine ⟨induced l.1 l.2, fun i => univ.filter fun u : Fin m => i ∈ l.1 u,
        fun i => univ.filter fun v : Fin n => i ∈ l.2 v, hE, hcard, ?_⟩
      exact induced_eq_biUnion l.1 l.2
  · rintro ⟨F, A, B, hEF, hcard, hF⟩
    unfold minimumAdded
    have hind : induced (fun u : Fin m => univ.filter fun i : Fin N => u ∈ A i)
        (fun v : Fin n => univ.filter fun i : Fin N => v ∈ B i) = F := by
      rw [hF, biUnion_eq_induced]
    have hmem : ((fun u : Fin m => univ.filter fun i : Fin N => u ∈ A i),
        (fun v : Fin n => univ.filter fun i : Fin N => v ∈ B i)) ∈
        (univ.filter fun labels : (Fin m → Finset (Fin N)) × (Fin n → Finset (Fin N)) =>
          E ⊆ induced labels.1 labels.2) := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      show E ⊆ induced _ _
      rw [hind]; exact hEF
    refine le_trans (Finset.inf_le hmem) ?_
    show (((induced (fun u : Fin m => univ.filter fun i : Fin N => u ∈ A i)
        (fun v : Fin n => univ.filter fun i : Fin N => v ∈ B i) \ E).card : ℕ) : WithTop ℕ) ≤ _
    rw [hind]
    exact_mod_cast hcard
