import OMAReductions.R_oeis_a286297_R1
import Mathlib

namespace A7A286297

open OMA.S_oeis_a286297

theorem lt_bound : ∀ (L : List ((ℕ × ℤ) × ℕ)) (e : (ℕ × ℤ) × ℕ), e ∈ L →
    e.2 < (L.map Prod.snd).sum + 1
  | [], e, h => absurd h List.not_mem_nil
  | x :: L, e, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      omega
    · have := lt_bound L e h
      omega

/-- The greedy value avoids the values of all earlier conflicting cells. -/
theorem next_spec (i : ℕ) (L : List ((ℕ × ℤ) × ℕ)) :
    ∀ e ∈ L, Conflict (cell i) e.1 → e.2 ≠ next i L := by
  have hne : ((L.map Prod.snd).sum + 1) ∈
      {v : ℕ | ∀ e ∈ L, Conflict (cell i) e.1 → e.2 ≠ v} := by
    intro e he _
    exact Nat.ne_of_lt (lt_bound L e he)
  exact Nat.sInf_mem ⟨_, hne⟩

theorem mem_fill : ∀ i j : ℕ, j < i → (cell j, a j) ∈ fill i
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, j, h => by
    show (cell j, a j) ∈ (cell i, next i (fill i)) :: fill i
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact List.mem_cons_of_mem _ (mem_fill i j h)
    · rw [h]
      exact List.mem_cons_self

theorem key {i j : ℕ} (hij : j < i) (hc : Conflict (cell i) (cell j)) : a i ≠ a j := by
  intro heq
  exact next_spec i (fill i) _ (mem_fill i j hij) hc heq.symm

theorem cell_eq (r : ℕ) (c : ℤ) (h1 : -(r : ℤ) ≤ c) (h2 : c ≤ r) :
    cell ((r : ℤ) ^ 2 + r + c).toNat = (r, c) := by
  have hnn : 0 ≤ (r : ℤ) ^ 2 + r + c := by nlinarith
  have hn : ((((r : ℤ) ^ 2 + r + c).toNat : ℕ) : ℤ) = (r : ℤ) ^ 2 + r + c :=
    Int.toNat_of_nonneg hnn
  have hs : Nat.sqrt ((r : ℤ) ^ 2 + r + c).toNat = r := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.sqrt_lt.mpr
      zify
      rw [hn]
      push_cast
      nlinarith
    · apply Nat.le_sqrt.mpr
      zify
      rw [hn]
      nlinarith
  unfold cell
  rw [hs, hn]
  ext
  · rfl
  · simp only
    ring

theorem injOn_of {S : Set ℕ} (col : ℕ → ℤ)
    (hS : ∀ r ∈ S, -(r : ℤ) ≤ col r ∧ col r ≤ r)
    (hconf : ∀ r1 r2 : ℕ, Conflict (r2, col r2) (r1, col r1))
    (hmono : ∀ r1 r2 : ℕ, r1 < r2 →
      (r1 : ℤ) ^ 2 + r1 + col r1 < (r2 : ℤ) ^ 2 + r2 + col r2) :
    Set.InjOn (fun r : ℕ => V r (col r)) S := by
  have lt_case : ∀ r1 r2 : ℕ, r1 ∈ S → r2 ∈ S → r1 < r2 → V r1 (col r1) ≠ V r2 (col r2) := by
    intro r1 r2 h1 h2 hlt
    obtain ⟨a1, b1⟩ := hS r1 h1
    obtain ⟨a2, b2⟩ := hS r2 h2
    have hm := hmono r1 r2 hlt
    have hi1 : 0 ≤ (r1 : ℤ) ^ 2 + r1 + col r1 := by nlinarith
    have hidx : ((r1 : ℤ) ^ 2 + r1 + col r1).toNat < ((r2 : ℤ) ^ 2 + r2 + col r2).toNat := by
      omega
    have hc : Conflict (cell ((r2 : ℤ) ^ 2 + r2 + col r2).toNat)
        (cell ((r1 : ℤ) ^ 2 + r1 + col r1).toNat) := by
      rw [cell_eq r2 (col r2) a2 b2, cell_eq r1 (col r1) a1 b1]
      exact hconf r1 r2
    exact (key hidx hc).symm
  intro r1 h1 r2 h2 heq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact lt_case r1 r2 h1 h2 h heq
  · exact lt_case r2 r1 h2 h1 h heq.symm

end A7A286297

open OMA.S_oeis_a286297 in
theorem OMA.solution : OMA.R_oeis_a286297_R1.H1 := by
  refine ⟨fun c => ?_, fun d _ => ?_, fun s _ => ?_⟩
  · exact A7A286297.injOn_of (S := {r : ℕ | |c| ≤ r}) (fun _ => c)
      (fun r hr => abs_le.mp hr)
      (fun r1 r2 => Or.inr (Or.inl rfl))
      (fun r1 r2 h => by
        have : (r1 : ℤ) < r2 := by exact_mod_cast h
        nlinarith)
  · exact A7A286297.injOn_of (S := {r : ℕ | |(r : ℤ) + d| ≤ r}) (fun r => (r : ℤ) + d)
      (fun r hr => abs_le.mp hr)
      (fun r1 r2 => Or.inr (Or.inr (Or.inl (by ring))))
      (fun r1 r2 h => by
        have : (r1 : ℤ) < r2 := by exact_mod_cast h
        nlinarith)
  · exact A7A286297.injOn_of (S := {r : ℕ | |s - r| ≤ r}) (fun r => s - (r : ℤ))
      (fun r hr => abs_le.mp hr)
      (fun r1 r2 => Or.inr (Or.inr (Or.inr (by ring))))
      (fun r1 r2 h => by
        have : (r1 : ℤ) < r2 := by exact_mod_cast h
        nlinarith)
