import OMAStatements.S_mo_160050


namespace ZA160050
open OMA.S_mo_160050 Finset

lemma score_some (key : Sheet) (i : Fin 91) (c : Fin 5) :
    score key (probe (some (i, c))) + (if key (question i) = 0 then 1 else 0)
      = score key (probe none) + (if key (question i) = c.succ then 1 else 0) := by
  unfold score probe
  simp only
  rw [← Finset.add_sum_erase univ _ (mem_univ (question i)),
    ← Finset.add_sum_erase univ (fun j => if (0 : Fin 6) = key j then 1 else 0) (mem_univ (question i))]
  have : ∑ x ∈ univ.erase (question i),
      (if Function.update (fun _ => (0 : Fin 6)) (question i) c.succ x = key x then 1 else 0)
      = ∑ x ∈ univ.erase (question i), (if (0 : Fin 6) = key x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp only [Function.update_self]
  by_cases h1 : key (question i) = 0
  · have h3 : c.succ ≠ key (question i) := by rw [h1]; exact Fin.succ_ne_zero c
    have h4 : key (question i) ≠ c.succ := fun h => h3 h.symm
    rw [if_neg h3, if_pos h1, if_pos h1.symm, if_neg h4]
    omega
  · by_cases h2 : key (question i) = c.succ
    · have h3 : c.succ = key (question i) := h2.symm
      have h5 : (0 : Fin 6) ≠ key (question i) := fun h => h1 h.symm
      rw [if_pos h3, if_neg h1, if_neg h5, if_pos h2]
      omega
    · have h3 : c.succ ≠ key (question i) := fun h => h2 h.symm
      have h5 : (0 : Fin 6) ≠ key (question i) := fun h => h1 h.symm
      rw [if_neg h3, if_neg h1, if_neg h5, if_neg h2]

lemma decode_eq (key : Sheet) (j : Fin 100) (hj : j.val < 91) :
    decode (fun p => score key (probe p)) j = key j := by
  unfold decode
  rw [dif_pos hj]
  simp only
  set i : Fin 91 := ⟨j.val, hj⟩ with hi
  have hq : question i = j := by
    apply Fin.ext; simp [question, hi]
  have key_opt : ∀ c : Fin 5, (score key (probe none) < score key (probe (some (i, c)))) ↔
      key j = c.succ := by
    intro c
    have h := score_some key i c
    rw [hq] at h
    by_cases h2 : key j = c.succ
    · have h1 : key j ≠ 0 := by rw [h2]; exact Fin.succ_ne_zero c
      rw [if_neg h1, if_pos h2] at h
      exact ⟨fun _ => h2, fun _ => by omega⟩
    · by_cases h1 : key j = 0
      · rw [if_pos h1, if_neg h2] at h
        exact ⟨fun h' => by omega, fun h' => absurd h' h2⟩
      · rw [if_neg h1, if_neg h2] at h
        exact ⟨fun h' => by omega, fun h' => absurd h' h2⟩
  by_cases h0 : key j = 0
  · have : ¬ (univ.filter fun c : Fin 5 =>
        score key (probe none) < score key (probe (some (i, c)))).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff]
      intro c _
      rw [key_opt c, h0]
      exact fun h => Fin.succ_ne_zero c h.symm
    rw [dif_neg this, h0]
  · obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr h0
    have hopt : (univ.filter fun c : Fin 5 =>
        score key (probe none) < score key (probe (some (i, c)))) = {k} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton, key_opt c, ← hk]
      exact ⟨fun h => (Fin.succ_inj.mp h.symm), fun h => by rw [h]⟩
    have hne : (univ.filter fun c : Fin 5 =>
        score key (probe none) < score key (probe (some (i, c)))).Nonempty := by
      rw [hopt]; exact singleton_nonempty k
    rw [dif_pos hne]
    simp only [hopt, min'_singleton]
    exact hk

end ZA160050

open OMA.S_mo_160050 ZA160050 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  refine ⟨by simp [Fintype.card_option], fun key => ?_⟩
  have hD : ∀ j : Fin 100, j.val < 91 → decode (fun p => score key (probe p)) j = key j :=
    fun j hj => decode_eq key j hj
  generalize decode (fun p => score key (probe p)) = D at hD
  have h91 : (univ.filter fun j : Fin 100 => j.val < 91).card = 91 := by rfl
  have h : (univ.filter fun j : Fin 100 => j.val < 91).card ≤ score key D := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    unfold score
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j.val < 91
    · simp [hj, hD j hj]
    · simp [hj]
  omega
