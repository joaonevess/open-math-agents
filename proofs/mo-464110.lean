import OMAStatements.S_mo_464110

namespace ZetaAux

lemma fold_max (l : List ℝ) : ∀ x0 : ℝ, x0 ≤ l.foldl max x0 ∧ (∀ y ∈ l, y ≤ l.foldl max x0) ∧
    (l.foldl max x0 = x0 ∨ l.foldl max x0 ∈ l) := by
  induction l with
  | nil => intro x0; simp
  | cons a l ih =>
    intro x0
    obtain ⟨h1, h2, h3⟩ := ih (max x0 a)
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hy
    · rcases h3 with h | h
      · rw [h]
        rcases le_total x0 a with hle | hle
        · right; simp [max_eq_right hle]
        · left; simp [max_eq_left hle]
      · right; exact List.mem_cons_of_mem _ h

lemma f_eq (x y : ℝ) : (x + y + |x - y|) / 2 = max x y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring

lemma trace_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    Matrix.trace (A * OMA.S_mo_464110.selector s * B * OMA.S_mo_464110.selector s) =
      OMA.S_mo_464110.score A B s := by
  classical
  unfold OMA.S_mo_464110.selector OMA.S_mo_464110.score
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.mul_diagonal, mul_ite, ite_mul, mul_one, mul_zero, one_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_irrel]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  simp [ite_mul, Finset.sum_ite_mem]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_464110.main := by
  classical
  intro n m _ A B _ _ initial hinit
  have hf : (fun x y : ℝ => (x + y + |x - y|) / 2) = max := by
    funext x y; exact ZetaAux.f_eq x y
  have hv : OMA.S_mo_464110.value m A B initial =
      ((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList.map
        (OMA.S_mo_464110.score A B)).foldl max (OMA.S_mo_464110.score A B initial) := by
    unfold OMA.S_mo_464110.value; rw [hf]
  have hinit_mem : initial ∈ (Finset.univ.powersetCard m : Finset (Finset (Fin n))) := by
    rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hinit⟩
  obtain ⟨h1, h2, h3⟩ := ZetaAux.fold_max
    ((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList.map
        (OMA.S_mo_464110.score A B)) (OMA.S_mo_464110.score A B initial)
  rw [← hv] at h1 h2 h3
  constructor
  · rcases h3 with h | h
    · exact ⟨initial, hinit, by rw [h, ZetaAux.trace_eq]⟩
    · obtain ⟨s, hs, hs2⟩ := List.mem_map.mp h
      refine ⟨s, ?_, by rw [ZetaAux.trace_eq, hs2]⟩
      have := Finset.mem_toList.mp hs
      exact (Finset.mem_powersetCard.mp this).2
  · rintro r ⟨s, hs, rfl⟩
    rw [ZetaAux.trace_eq]
    apply h2
    apply List.mem_map.mpr
    refine ⟨s, Finset.mem_toList.mpr ?_, rfl⟩
    rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hs⟩
