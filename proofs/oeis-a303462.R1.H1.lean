import OMAReductions.R_oeis_a303462_R1
import Mathlib

namespace A7A303462

open OMA.S_oeis_a303462

/-- The repunit with `i + 1` ones. -/
def rep (i : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate (i + 1) 1)

theorem digits_rep (i : ℕ) : Nat.digits 10 (rep i) = List.replicate (i + 1) 1 := by
  unfold rep
  apply Nat.digits_ofDigits _ (by norm_num)
  · intro l hl
    rw [List.eq_of_mem_replicate hl]
    norm_num
  · intro h
    rw [List.getLast_replicate]
    norm_num

/-- The repunits form a valid sequence: their digit string is all ones. -/
theorem valid_rep : Valid rep := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have h1 := congrArg (Nat.digits 10) h
    rw [digits_rep, digits_rep] at h1
    have h2 := congrArg List.length h1
    simp only [List.length_replicate] at h2
    omega
  · intro i
    apply Nat.pos_of_ne_zero
    intro h
    have h1 := digits_rep i
    rw [h, Nat.digits_zero] at h1
    have h2 := congrArg List.length h1
    simp at h2
  · intro N
    have hall : ∀ x ∈ digitStr rep N, x = 1 := by
      intro x hx
      simp only [digitStr, List.mem_flatten, List.mem_map] at hx
      obtain ⟨l, ⟨j, _, rfl⟩, hx⟩ := hx
      rw [digits_rep, List.reverse_replicate] at hx
      exact List.eq_of_mem_replicate hx
    intro i hi
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega),
      hall _ (List.getElem_mem _), hall _ (List.getElem_mem _)]

end A7A303462

theorem OMA.solution : OMA.R_oeis_a303462_R1.H1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨A7A303462.rep, A7A303462.valid_rep, fun i hi => ?_⟩
    simp [OMA.S_oeis_a303462.terms] at hi
  | succ k ih =>
    obtain ⟨f, hf, hfk⟩ := ih
    have hlen := OMA.R_oeis_a303462_R1.terms_length k
    have hne : f k ∈ {m : ℕ | OMA.S_oeis_a303462.Extendable
        (OMA.S_oeis_a303462.terms k ++ [m])} := by
      refine ⟨f, hf, fun i hi => ?_⟩
      rw [List.length_append, hlen, List.length_singleton] at hi
      rcases Nat.lt_or_ge i k with h | h
      · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact h)]
        exact hfk i (by rw [hlen]; exact h)
      · have hik : i = k := by omega
        subst hik
        rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
        rfl
    exact Nat.sInf_mem ⟨_, hne⟩
