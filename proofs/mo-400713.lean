import OMAStatements.S_mo_400713

universe u

theorem ZetaAux.part1 {α : Type u} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) :
    0 < (OMA.S_mo_400713.adjacency p t * OMA.S_mo_400713.adjacency p t * OMA.S_mo_400713.adjacency p t).trace ↔
        ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ OMA.S_mo_400713.candidate p i j k := by
  classical
  set A := OMA.S_mo_400713.adjacency p t with hA
  have htr : (A * A * A).trace = ∑ a, ∑ c, ∑ b, A a b * A b c * A c a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  rw [htr]
  have hAdef : ∀ i j, A i j = if i ≠ j ∧ t ≤ dist (p i) (p j) then 1 else 0 := by
    intro i j
    simp only [hA, OMA.S_mo_400713.adjacency]
  simp only [Finset.sum_pos_iff, Finset.mem_univ, true_and, hAdef]
  constructor
  · rintro ⟨a, c, b, h⟩
    refine ⟨a, b, c, ?_⟩
    simp only [Nat.pos_iff_ne_zero, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [OMA.S_mo_400713.candidate, le_min_iff]
    exact ⟨h1.1, h2.1, h3.1, h1.2, h2.2, h3.2⟩
  · rintro ⟨a, b, c, h1, h2, h3, h4⟩
    refine ⟨a, c, b, ?_⟩
    simp only [OMA.S_mo_400713.candidate, le_min_iff] at h4
    simp [h1, h2, h3, h4.1, h4.2.1, h4.2.2]

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  intro α _ n p
  refine ⟨fun t => ZetaAux.part1 p t, ?_⟩
  intro hn
  classical
  let S : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun x => x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1)
  have hne : S.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    simp [S, Fin.ext_iff]
  obtain ⟨⟨a, b, c⟩, hmem, hmax⟩ := Finset.exists_max_image S
    (fun x => OMA.S_mo_400713.candidate p x.1 x.2.1 x.2.2) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hab, hbc, hca⟩ := hmem
  have key : ∀ t : ℝ, (∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ OMA.S_mo_400713.candidate p i j k) ↔
      t ≤ OMA.S_mo_400713.candidate p a b c := by
    intro t
    constructor
    · rintro ⟨i, j, k, h1, h2, h3, h4⟩
      have := hmax (i, j, k) (by simp [S, h1, h2, h3])
      exact le_trans h4 this
    · intro h
      exact ⟨a, b, c, hab, hbc, hca, h⟩
  have hcand : OMA.S_mo_400713.candidate p a b c = dist (p a) (p b) ∨
      OMA.S_mo_400713.candidate p a b c = dist (p b) (p c) ∨
      OMA.S_mo_400713.candidate p a b c = dist (p c) (p a) := by
    unfold OMA.S_mo_400713.candidate
    rcases min_choice (dist (p b) (p c)) (dist (p c) (p a)) with h | h
    · rcases min_choice (dist (p a) (p b)) (min (dist (p b) (p c)) (dist (p c) (p a))) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (h'.trans h))
    · rcases min_choice (dist (p a) (p b)) (min (dist (p b) (p c)) (dist (p c) (p a))) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (h'.trans h))
  rcases hcand with h | h | h
  · exact ⟨a, b, hab, fun t => (ZetaAux.part1 p t).trans (by rw [key, h])⟩
  · exact ⟨b, c, hbc, fun t => (ZetaAux.part1 p t).trans (by rw [key, h])⟩
  · exact ⟨c, a, hca, fun t => (ZetaAux.part1 p t).trans (by rw [key, h])⟩
