import OMAReductions.R_oeis_a117149_R1
import Mathlib

namespace A5A117149

open OMA.S_oeis_a117149

lemma st_succ (m : ℕ) : st (m + 1) =
    ((if (m + 2) % 2 = 0 then (st m).1 + (m + 2) else sInf {x : ℕ | 0 < x ∧ x ∉ (st m).2}),
     insert (if (m + 2) % 2 = 0 then (st m).1 + (m + 2)
       else sInf {x : ℕ | 0 < x ∧ x ∉ (st m).2}) (st m).2) := by
  rw [st]

lemma st0 : st 0 = (1, {1}) := by rw [st]

lemma st1 : st 1 = (3, {3, 1}) := by
  rw [st_succ, st0]
  simp

lemma st2 : st 2 = (2, {2, 3, 1}) := by
  rw [st_succ, st1]
  have h : sInf {x : ℕ | 0 < x ∧ ¬x = 3 ∧ ¬x = 1} = 2 := by
    apply le_antisymm
    · apply Nat.sInf_le
      simp
    · apply le_csInf ⟨2, by simp⟩
      rintro b ⟨hb0, hb3, hb1⟩
      omega
  simp [h]

lemma st3 : st 3 = (6, {6, 2, 3, 1}) := by
  rw [st_succ, st2]
  simp

lemma st4 : st 4 = (4, {4, 6, 2, 3, 1}) := by
  rw [st_succ, st3]
  have h : sInf {x : ℕ | 0 < x ∧ ¬x = 6 ∧ ¬x = 2 ∧ ¬x = 3 ∧ ¬x = 1} = 4 := by
    apply le_antisymm
    · apply Nat.sInf_le
      simp
    · apply le_csInf ⟨4, by simp⟩
      rintro b ⟨hb0, hb6, hb2, hb3, hb1⟩
      omega
  simp [h]

lemma mem_mono (m : ℕ) : ∀ k, (st m).2 ⊆ (st (m + k)).2
  | 0 => by simp
  | k + 1 => by
    rw [← add_assoc, st_succ]
    exact (mem_mono m k).trans (Finset.subset_insert _ _)

lemma four_mem (m : ℕ) (hm : 4 ≤ m) : 4 ∈ (st m).2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 + k := ⟨m - 4, by omega⟩
  apply mem_mono 4 k
  rw [st4]
  simp

lemma ne_four (m : ℕ) (hm : 4 ≤ m) : (st (m + 1)).1 ≠ 4 := by
  rw [st_succ]
  split_ifs with h
  · simp only
    omega
  · simp only
    intro heq
    have hne : {x : ℕ | 0 < x ∧ x ∉ (st m).2}.Nonempty := by
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert 0 (st m).2)
      rw [Finset.mem_insert, not_or] at hx
      exact ⟨x, Nat.pos_of_ne_zero hx.1, hx.2⟩
    have hmem := Nat.sInf_mem hne
    rw [heq] at hmem
    exact hmem.2 (four_mem m hm)

end A5A117149

open A5A117149 in
theorem OMA.solution : OMA.R_oeis_a117149_R1.H1 := by
  intro m hm
  unfold OMA.S_oeis_a117149.A094077 at hm
  by_contra hne
  rcases (show m ≤ 4 ∨ 6 ≤ m by omega) with h | h
  · interval_cases m
    · rw [show 0 - 1 = 0 from rfl, st0] at hm
      simp at hm
    · rw [show 1 - 1 = 0 from rfl, st0] at hm
      simp at hm
    · rw [show 2 - 1 = 1 from rfl, st1] at hm
      simp at hm
    · rw [show 3 - 1 = 2 from rfl, st2] at hm
      simp at hm
    · rw [show 4 - 1 = 3 from rfl, st3] at hm
      simp at hm
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega] at hm
    exact ne_four k (by omega) hm
