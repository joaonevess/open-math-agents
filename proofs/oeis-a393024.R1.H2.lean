import OMAReductions.R_oeis_a393024_R1
import Mathlib

namespace A9T393024

open OMA.S_oeis_a393024

lemma of_list (L : List (ℕ × ℕ)) (hne : 0 < L.length)
    (hp : ∀ p ∈ L, 1 ≤ p.1 ∧ 2 ≤ p.2)
    (hpw : L.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2))
    (hmin : L[0].1 = 1 → ∀ y : ℕ, 1 < y → (∀ h1 : 1 < L.length, L[1].2 < y) → L[0].2 ≤ y) :
    IsTerm (L.map (fun p => p.1 ^ p.2)).sum := by
  rw [List.pairwise_iff_getElem] at hpw
  refine ⟨L.length, hne, fun i => L[i.1].1, fun i => L[i.1].2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (hp _ (List.getElem_mem _)).1
  · intro i j hij; exact (hpw i j i.2 j.2 hij).1
  · intro i j hij; exact (hpw i j i.2 j.2 hij).2
  · intro i; exact (hp _ (List.getElem_mem _)).2
  · exact hmin
  · exact Fin.sum_univ_fun_getElem L (fun p => p.1 ^ p.2)

lemma key (u : Fin 2) (M : List (ℕ × ℕ)) (hne : 0 < M.length)
    (hp : ∀ p ∈ M, 2 ≤ p.1 ∧ 2 ≤ p.2)
    (hpw : M.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2)) :
    IsTerm (u.val + (M.map (fun p => p.1 ^ p.2)).sum) := by
  rcases u with ⟨u, hu⟩
  have hu' : u = 0 ∨ u = 1 := by omega
  rcases hu' with rfl | rfl
  · simp only [zero_add]
    refine of_list M hne (fun p hp' => ⟨by have := (hp p hp').1; omega, (hp p hp').2⟩) hpw ?_
    intro h; have := (hp _ (List.getElem_mem hne)).1; omega
  · have hL := of_list ((1, M[0].2 + 1) :: M) (by simp) ?_ ?_ ?_
    · simpa [add_comm] using hL
    · intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · have := (hp _ (List.getElem_mem hne)).2; simp; omega
      · exact ⟨by have := (hp p hp').1; omega, (hp p hp').2⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro p hp'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp'
      refine ⟨by have := (hp _ (List.getElem_mem hi)).1; simp only; omega, ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · have := (List.pairwise_iff_getElem.mp hpw 0 i hne hi hi0).2
        simp only; omega
    · intro _ y _ h
      have := h (by simp; omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this ⊢
      omega

theorem h2 : ∀ r b : ℕ, 1 < b → r < b ^ 3 → (∃ (u : Fin 2) (l : List (ℕ × ℕ)), (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
    l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
    u.val + (l.map (fun p => p.1 ^ p.2)).sum = r) → IsTerm (r + b ^ 2) := by
  rintro r b hb hr ⟨u, l, hl, hpw, rfl⟩
  have hlt : ∀ p ∈ l, p.1 < b := by
    intro p hp
    have h1 : p.1 ^ p.2 ≤ (l.map (fun p => p.1 ^ p.2)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hp)
    have h2 : p.1 ^ 3 ≤ p.1 ^ p.2 :=
      Nat.pow_le_pow_right (by have := (hl p hp).1; omega) (hl p hp).2
    have h3 : p.1 ^ 3 < b ^ 3 := by omega
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
  have := key u (l ++ [(b, 2)]) (by simp) ?_ ?_
  · simpa [add_assoc] using this
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨(hl p hp).1, by have := (hl p hp).2; omega⟩
    · rw [List.mem_singleton] at hp; subst hp; exact ⟨by omega, le_refl _⟩
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc; subst hc
    exact ⟨hlt a ha, by have := (hl a ha).2; simp only; omega⟩

end A9T393024

theorem OMA.solution : OMA.R_oeis_a393024_R1.H2 := A9T393024.h2
