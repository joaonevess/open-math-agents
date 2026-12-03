import OMAStatements.S_mo_264734

namespace ZetaAux264734

lemma row1 {d : ℕ} (r : Fin d → Bool) (a : Fin d) :
    1 ≤ (if ∀ j k, r j = r k then 1 else 0) + ∑ j, (if r a = r j then 0 else 1) := by
  by_cases h : ∀ j k, r j = r k
  · rw [if_pos h]; omega
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, k, hjk⟩ := h
    obtain ⟨m, hm⟩ : ∃ m, r a ≠ r m := by
      by_cases h1 : r a = r j
      · exact ⟨k, by rw [h1]; exact hjk⟩
      · exact ⟨j, h1⟩
    have := Finset.single_le_sum (f := fun j => if r a = r j then 0 else 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    simp only [hm, if_false] at this
    omega

lemma row2 {d : ℕ} (r : Fin d → Bool) (a b c : Fin d) :
    2 * (if ∀ j k, r j = r k then 1 else 0) + (if r a = r b then 0 else 1)
      + (if r b = r c then 0 else 1) + (if r c = r a then 0 else 1) ≤ 2 := by
  by_cases h : ∀ j k, r j = r k
  · rw [if_pos h, if_pos (h a b), if_pos (h b c), if_pos (h c a)]
  · rw [if_neg h]
    cases hx : r a <;> cases hy : r b <;> cases hz : r c <;> simp

lemma row3 {d : ℕ} (r : Fin d → Bool) (a b u v : Fin d) :
    2 * (if ∀ j k, r j = r k then 1 else 0) + (if r a = r b then 0 else 1)
      + (if r u = r v then 0 else 1) + (r u).toNat + (r v).toNat ≤ 2 + (r a).toNat + (r b).toNat := by
  by_cases h : ∀ j k, r j = r k
  · rw [if_pos h, if_pos (h a b), if_pos (h u v), h u a, h v a, h b a]
  · rw [if_neg h]
    cases hx : r a <;> cases hy : r b <;> cases hz : r u <;> cases hw : r v <;> simp

end ZetaAux264734

theorem OMA.solution : type_of% @OMA.S_mo_264734.main := by
  intro n d X
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have h2 : ∑ j, OMA.S_mo_264734.distance X a j
        = ∑ i, ∑ j, (if X i a = X i j then 0 else 1) := by
      unfold OMA.S_mo_264734.distance; exact Finset.sum_comm
    rw [h2, OMA.S_mo_264734.constantRows, ← Finset.sum_add_distrib]
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => ZetaAux264734.row1 (X i) a)
  · intro a b c
    have e : 2 * OMA.S_mo_264734.constantRows X + OMA.S_mo_264734.distance X a b
        + OMA.S_mo_264734.distance X b c + OMA.S_mo_264734.distance X c a
        = ∑ i, (2 * (if ∀ j k, X i j = X i k then 1 else 0) + (if X i a = X i b then 0 else 1)
          + (if X i b = X i c then 0 else 1) + (if X i c = X i a then 0 else 1)) := by
      unfold OMA.S_mo_264734.constantRows OMA.S_mo_264734.distance
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    calc _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum (fun i _ => ZetaAux264734.row2 (X i) a b c)
      _ = 2 * n := by simp [mul_comm]
  · intro a b u v
    have e : 2 * OMA.S_mo_264734.constantRows X + OMA.S_mo_264734.distance X a b
        + OMA.S_mo_264734.distance X u v + OMA.S_mo_264734.columnSum X u
        + OMA.S_mo_264734.columnSum X v
        = ∑ i, (2 * (if ∀ j k, X i j = X i k then 1 else 0) + (if X i a = X i b then 0 else 1)
          + (if X i u = X i v then 0 else 1) + (X i u).toNat + (X i v).toNat) := by
      unfold OMA.S_mo_264734.constantRows OMA.S_mo_264734.distance OMA.S_mo_264734.columnSum
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have e2 : 2 * n + OMA.S_mo_264734.columnSum X a + OMA.S_mo_264734.columnSum X b
        = ∑ i, (2 + (X i a).toNat + (X i b).toNat) := by
      unfold OMA.S_mo_264734.columnSum
      simp only [Finset.sum_add_distrib]
      simp [mul_comm]
    rw [e, e2]
    exact Finset.sum_le_sum (fun i _ => ZetaAux264734.row3 (X i) a b u v)
