import OMAReductions.R_oeis_a216231_R1

open OMA.S_oeis_a216231

namespace A7A216


lemma len (n : ℕ) : (seqList n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqList, ih]

lemma getD_succ {n i : ℕ} (hi : i < n + 2) : (seqList (n + 1)).getD i 0 = (seqList n).getD i 0 := by
  simp only [seqList]
  rw [List.getD_append _ _ _ _ (by rw [len]; exact hi)]

lemma stable {n : ℕ} : ∀ m, n ≤ m → ∀ i, i < n + 2 → (seqList m).getD i 0 = (seqList n).getD i 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro i _; rfl
  | succ m hm ih =>
    intro i hi
    rw [getD_succ (by omega), ih i hi]

lemma getD_eq_a {n i : ℕ} (hi : i < n + 2) : (seqList n).getD i 0 = a i := by
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · unfold a
    exact stable (n := i) n (by omega) i (by omega)
  · have : i = n + 1 := by omega
    subst this
    unfold a
    rw [getD_succ (by omega)]

lemma a_succ_succ (n : ℕ) : a (n + 2) = step (seqList n) := by
  unfold a
  rw [show n + 2 = (n + 1) + 1 from rfl, getD_succ (by omega)]
  simp only [seqList]
  rw [List.getD_append_right _ _ _ _ (by rw [len])]
  simp [len]

lemma step_spec (n : ℕ) :
    (∃ k, step (seqList n) = a (n + 1) + a k ∧ (a (n + 1) + a k).Prime) ∨
    step (seqList n) = a (n + 1) + a n := by
  unfold step
  simp only [len, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  rw [getD_eq_a (by omega : n + 1 < n + 2), getD_eq_a (by omega : n < n + 2)]
  split
  · rename_i k hk
    left
    have hmem := List.mem_of_getLast? hk
    rw [List.mem_filter] at hmem
    obtain ⟨hr, hp⟩ := hmem
    rw [List.mem_range] at hr
    simp only [decide_eq_true_eq] at hp
    rw [getD_eq_a (by omega : k < n + 2)] at hp ⊢
    exact ⟨k, rfl, hp.2⟩
  · right; rfl

end A7A216

theorem OMA.solution : OMA.R_oeis_a216231_R1.H2 := by
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    rcases n with _ | n
    · show a 0 ≤ a 1
      decide
    · rw [A7A216.a_succ_succ]
      rcases A7A216.step_spec n with ⟨k, hk, _⟩ | h
      · rw [hk]; omega
      · rw [h]; omega
  · intro j hj
    rw [A7A216.a_succ_succ] at hj ⊢
    rcases A7A216.step_spec j with ⟨k, hk, hp⟩ | h
    · rw [hk] at hj; exact absurd hp hj
    · rw [h]; ring
