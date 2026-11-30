import OMAReductions.R_Erdos322_erdos_322_R3

open Erdos322

namespace A7E322R3

lemma le_of_sum {k : ℕ} (hk : 1 ≤ k) (b : Fin k → ℕ) (n : ℕ) (hs : ∑ i, b i ^ k = n) (i : Fin k) :
    b i ≤ n := by
  have h1 : b i ^ k ≤ ∑ i, b i ^ k :=
    Finset.single_le_sum (f := fun i => b i ^ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : b i ≤ b i ^ k := by
    rcases Nat.eq_zero_or_pos (b i) with h | h
    · rw [h]; exact Nat.zero_le _
    · exact Nat.le_self_pow (by omega) _
  omega

end A7E322R3

open A7E322R3 in
theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  intro k m N hk
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Fin (m+1) → Fin k → Fin (2*N+1) =>
    ∑ i, (a 0 i : ℕ)^k) (t := Finset.Ioc N (2*N)) (fun a ha => (Finset.mem_filter.mp ha).2.2.1)]
  apply Finset.sum_le_sum
  intro n hn
  unfold representationCount
  refine le_trans (Finset.card_le_card_of_injOn
    (t := Fintype.piFinset fun _ : Fin (m+1) =>
      ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
        (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)))
    (fun a : Fin (m+1) → Fin k → Fin (2*N+1) => fun j i =>
      (⟨(a j i : ℕ) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1)))
    ?_ ?_) ?_
  rotate_left 2
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨hpos, _, hrow⟩, hsum⟩ := ha
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro j
    have hj : ∑ i, (a j i : ℕ) ^ k = n := (hrow j).trans hsum
    have hle : ∀ i, (a j i : ℕ) ≤ n := le_of_sum (by omega) (fun i => (a j i : ℕ)) n hj
    have hval : ∀ i, (a j i : ℕ) % (n+1) = (a j i : ℕ) := by
      intro i
      exact Nat.mod_eq_of_lt (by have := hle i; omega)
    simp only [Fin.val_mk, hval]
    exact ⟨hpos j, hj⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨⟨_, _, hrowa⟩, hsuma⟩ := ha
    obtain ⟨⟨_, _, hrowb⟩, hsumb⟩ := hb
    funext j i
    have hla := le_of_sum (by omega) (fun i => (a j i : ℕ)) n ((hrowa j).trans hsuma) i
    have hlb := le_of_sum (by omega) (fun i => (b j i : ℕ)) n ((hrowb j).trans hsumb) i
    have := congrArg (fun f => ((f j i : Fin (n+1)) : ℕ)) hab
    simp only at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext this
