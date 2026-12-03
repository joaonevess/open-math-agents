import OMAStatements.S_mo_401998

namespace Z401998

open OMA.S_mo_401998

theorem comp_zero : compositions 0 = {[]} := by
  rw [compositions]

theorem comp_succ (j : ℕ) : compositions (j + 1) = (Finset.range (j + 1)).attach.biUnion fun t =>
    (compositions t.val).image (List.cons (j + 1 - t.val)) := by
  rw [compositions]

theorem table_zero (α : ℂ) (n : ℕ) : table α n 0 = 1 := by
  rw [table]

theorem table_succ (α : ℂ) (n j : ℕ) : table α n (j + 1) = ∑ t ∈ (Finset.range (j + 1)).attach,
      α ^ (j - t.val) * (n.ascFactorial (3 * (j + 1 - t.val)) : ℂ) *
        table α (n + 3 * (j + 1 - t.val) - 1) t.val := by
  rw [table]

theorem len_le : ∀ k, ∀ rs ∈ compositions k, rs.length ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rs hrs
    cases k with
    | zero =>
      rw [comp_zero] at hrs
      simp at hrs
      subst hrs
      simp
    | succ j =>
      rw [comp_succ] at hrs
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image] at hrs
      obtain ⟨⟨t, ht⟩, x, hx, rfl⟩ := hrs
      have htj : t < j + 1 := Finset.mem_range.mp ht
      have := ih t htj x hx
      simp only [List.length_cons]
      omega

theorem main_gen (α : ℂ) : ∀ k n, ∑ rs ∈ compositions k, α ^ (k - rs.length) * (risingProduct n rs : ℂ)
    = table α n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n
    cases k with
    | zero =>
      rw [comp_zero, table_zero]
      simp [risingProduct]
    | succ j =>
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (j + 1)).attach)
          (fun t : {x // x ∈ Finset.range (j + 1)} =>
            (compositions t.val).image (List.cons (j + 1 - t.val))) := by
        rintro ⟨t1, h1⟩ _ ⟨t2, h2⟩ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl1 hl2
        simp only [Finset.mem_image] at hl1 hl2
        obtain ⟨x1, _, rfl⟩ := hl1
        obtain ⟨x2, _, h⟩ := hl2
        have hh := (List.cons.inj h).1
        have a1 := Finset.mem_range.mp h1
        have a2 := Finset.mem_range.mp h2
        apply hne
        have hh' : j + 1 - t2 = j + 1 - t1 := hh
        have : t1 = t2 := by omega
        subst this
        rfl
      rw [comp_succ, Finset.sum_biUnion hdisj, table_succ]
      refine Finset.sum_congr rfl ?_
      rintro ⟨t, ht⟩ _
      have htj : t < j + 1 := Finset.mem_range.mp ht
      simp only
      rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2),
        ← ih t htj (n + 3 * (j + 1 - t) - 1), Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hl := len_le t x hx
      simp only [List.length_cons, risingProduct]
      have : j + 1 - (x.length + 1) = (j - t) + (t - x.length) := by omega
      rw [this, pow_add]
      push_cast
      ring

theorem mainproof : ∀ (n k : ℕ) (a : ℂ), a ≠ -1 →
    (∑ rs ∈ compositions k, (-(a/(1+a))) ^ (k-rs.length) * (risingProduct n rs : ℂ)) =
      table (-(a/(1+a))) n k := by
  intro n k a _
  exact main_gen _ k n

end Z401998

theorem OMA.solution : type_of% @OMA.S_mo_401998.main := Z401998.mainproof
