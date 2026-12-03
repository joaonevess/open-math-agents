import OMAStatements.S_mo_459083

namespace ZetaAux
lemma pow2_mod3 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega
end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_459083.main := by
  intro n hn
  by_cases h3 : n = 3
  · subst h3; decide
  by_cases h4 : n = 4
  · subst h4; decide
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have hf : OMA.S_mo_459083.facets (k + 5) = [k + 5 + 1, 2 * (k + 5), 2 ^ (k + 5)] := by
    simp [OMA.S_mo_459083.facets]
  rw [hf]
  have hp := ZetaAux.pow2_mod3 (k + 5)
  have hl : ([k + 5 + 1, 2 * (k + 5), 2 ^ (k + 5)] : List ℕ).length = 3 := rfl
  rw [hl]
  generalize 2 ^ (k + 5) = t at hp ⊢
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  split_ifs at hp <;> omega
