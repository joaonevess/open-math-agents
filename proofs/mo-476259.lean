import OMAStatements.S_mo_476259
import Mathlib

namespace ZetaAux
open OMA.S_mo_476259

lemma mw_pos (n : ℕ) (s : Finset ℕ) (h : admissible s) :
    matchingWeight n s = ∏ i ∈ Finset.range n, vertexWeight s i := by
  unfold matchingWeight
  rw [if_pos h]

lemma mw_neg (n : ℕ) (s : Finset ℕ) (h : ¬ admissible s) : matchingWeight n s = 0 := by
  unfold matchingWeight
  rw [if_neg h]

lemma stepA (n : ℕ) (t : Finset ℕ) (ht : t ∈ (Finset.range (n + 1)).powerset) :
    matchingWeight (n + 2) t = 2 * matchingWeight (n + 1) t := by
  have hsub : t ⊆ Finset.range (n + 1) := Finset.mem_powerset.1 ht
  have hn1 : n + 1 ∉ t := fun h => by simpa using hsub h
  have hn2 : n + 2 ∉ t := fun h => by simpa using hsub h
  by_cases hadm : admissible t
  · rw [mw_pos _ _ hadm, mw_pos _ _ hadm]
    have e : n + 2 = (n + 1) + 1 := rfl
    rw [e, Finset.prod_range_succ]
    have : vertexWeight t (n + 1) = 2 := by
      simp [vertexWeight, hn1, hn2]
    rw [this]; ring
  · rw [mw_neg _ _ hadm, mw_neg _ _ hadm]; ring

lemma stepB (n : ℕ) (t : Finset ℕ) (ht : t ∈ (Finset.range n).powerset) :
    matchingWeight (n + 2) (insert (n + 1) t) =
      (Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1) * matchingWeight n t := by
  have hsub : t ⊆ Finset.range n := Finset.mem_powerset.1 ht
  have hlt : ∀ i ∈ t, i < n := fun i hi => Finset.mem_range.1 (hsub hi)
  have hn : n ∉ t := fun h => by simpa using hlt n h
  have hn1 : n + 1 ∉ t := fun h => by have := hlt _ h; omega
  have hn2 : n + 1 + 1 ∉ t := fun h => by have := hlt _ h; omega
  by_cases hadm : admissible t
  · have hadm' : admissible (insert (n + 1) t) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_insert]
        rintro (h | h)
        · omega
        · exact hadm.1 h
      · intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · rw [Finset.mem_insert]
          rintro (h | h)
          · omega
          · exact hn2 h
        · have := hlt i hi
          rw [Finset.mem_insert]
          rintro (h | h)
          · omega
          · exact hadm.2 i hi h
    rw [mw_pos _ _ hadm', mw_pos _ _ hadm]
    have e : n + 2 = (n + 1) + 1 := rfl
    rw [e, Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : vertexWeight (insert (n + 1) t) (n + 1) =
        Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1 := by
      simp [vertexWeight]
    have h2 : vertexWeight (insert (n + 1) t) n = 1 := by
      simp [vertexWeight, hn]
    have h3 : ∏ i ∈ Finset.range n, vertexWeight (insert (n + 1) t) i =
        ∏ i ∈ Finset.range n, vertexWeight t i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have a1 : i ≠ n + 1 := by omega
      have a2 : i + 1 ≠ n + 1 := by omega
      have a3 : i ≠ n := by omega
      simp [vertexWeight, a1, a3]
    rw [h1, h2, h3]; ring
  · have hnadm : ¬ admissible (insert (n + 1) t) := by
      intro h
      apply hadm
      refine ⟨?_, ?_⟩
      · intro h0
        exact h.1 (Finset.mem_insert_of_mem h0)
      · intro i hi hi1
        exact h.2 i (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hi1)
    rw [mw_neg _ _ hnadm, mw_neg _ _ hadm]; ring

lemma stepB0 (n : ℕ) (t : Finset ℕ) :
    matchingWeight (n + 2) (insert (n + 1) (insert n t)) = 0 := by
  apply mw_neg
  intro h
  exact h.2 n (Finset.mem_insert_of_mem (Finset.mem_insert_self n t)) (Finset.mem_insert_self _ _)

lemma recur (n : ℕ) : matchingFormula (n + 2) = 2 * matchingFormula (n + 1) +
    (Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1) * matchingFormula n := by
  unfold matchingFormula
  have e : Finset.range (n + 2) = insert (n + 1) (Finset.range (n + 1)) := Finset.range_add_one
  rw [e, Finset.sum_powerset_insert (by simp)]
  have hA : ∑ t ∈ (Finset.range (n + 1)).powerset, matchingWeight (n + 2) t =
      2 * ∑ t ∈ (Finset.range (n + 1)).powerset, matchingWeight (n + 1) t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (stepA n)
  have e2 : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
  have hB : ∑ t ∈ (Finset.range (n + 1)).powerset, matchingWeight (n + 2) (insert (n + 1) t) =
      (Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1) *
        ∑ t ∈ (Finset.range n).powerset, matchingWeight n t := by
    rw [e2, Finset.sum_powerset_insert (by simp)]
    have h0 : ∑ t ∈ (Finset.range n).powerset,
        matchingWeight (n + 2) (insert (n + 1) (insert n t)) = 0 :=
      Finset.sum_eq_zero (fun t _ => stepB0 n t)
    rw [h0, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl (stepB n)
  rw [hA, hB]

lemma base0 : matchingFormula 0 = 1 := by
  unfold matchingFormula
  simp only [Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton]
  rw [mw_pos _ _ (by simp [admissible])]
  simp

lemma base1 : matchingFormula 1 = 1 := by
  unfold matchingFormula
  have hp : (Finset.range 1).powerset = {∅, {0}} := by decide
  rw [hp, Finset.sum_pair (by simp)]
  have h0 : matchingWeight 1 ∅ = 1 := by
    rw [mw_pos _ _ (by simp [admissible])]
    simp [vertexWeight]
  have h1 : matchingWeight 1 {0} = 0 := by
    apply mw_neg
    intro h
    exact h.1 (by simp)
  rw [h0, h1]; simp

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_476259.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [OMA.S_mo_476259.gessel, ZetaAux.base0]
    | 1, _ => rw [OMA.S_mo_476259.gessel, ZetaAux.base1]
    | n + 2, ih =>
      rw [OMA.S_mo_476259.gessel, ZetaAux.recur, ih (n + 1) (by omega), ih n (by omega)]
