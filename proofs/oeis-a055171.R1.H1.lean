import OMAReductions.R_oeis_a055171_R1

namespace A7A055171

open OMA.S_oeis_a055171

lemma step_le (n v : ℕ) : (stage n).count v ≤ (stage (n+1)).count v := by
  rw [stage, List.count_append]; omega

lemma mono {n t : ℕ} (h : n ≤ t) (v : ℕ) : (stage n).count v ≤ (stage t).count v := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (step_le k v)

lemma persists {s t v : ℕ} (hst : s ≤ t) (h : v ∈ stage s) : v ∈ stage t :=
  List.count_pos_iff.mp ((List.count_pos_iff.mpr h).trans_le (mono hst v))

lemma grows {n v : ℕ} (h : v ∈ stage n) : (stage n).count v < (stage (n+1)).count v := by
  rw [stage, List.count_append]
  have hm : v ∈ nextSegment (stage n) :=
    List.mem_flatMap.mpr ⟨v, List.mem_eraseDups.mpr h, by simp⟩
  have := List.count_pos_iff.mpr hm
  omega

lemma origin (n : ℕ) : ∀ y ∈ stage n,
    y = 1 ∨ ∃ j < n, ∃ z ∈ stage j, y = (stage j).count z := by
  induction n with
  | zero =>
    intro y hy
    left
    simpa [stage] using hy
  | succ n ih =>
    intro y hy
    rw [stage, List.mem_append] at hy
    rcases hy with hy | hy
    · rcases ih y hy with h | ⟨j, hj, z, hz, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, z, hz, he⟩
    · obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.mp hy
      have hw' : w ∈ stage n := List.mem_eraseDups.mp hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hyw
      rcases hyw with rfl | rfl
      · rcases ih y hw' with h | ⟨j, hj, z, hz, he⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, z, hz, he⟩
      · exact Or.inr ⟨n, by omega, w, hw', rfl⟩

lemma one_mem (n : ℕ) : 1 ∈ stage n := persists (Nat.zero_le n) (by simp [stage])

lemma one_count (n : ℕ) (hn : 0 < n) : 2 ≤ (stage n).count 1 := by
  have h0 : (stage 0).count 1 = 1 := by simp [stage]
  have h1 : (stage 0).count 1 < (stage 1).count 1 := grows (one_mem 0)
  have h2 := mono (show 1 ≤ n by omega) 1
  omega

end A7A055171

open A7A055171 in
theorem OMA.solution : OMA.R_oeis_a055171_R1.H1 := by
  intro n hn x hx hmax hmem
  rcases origin n _ hmem with h | ⟨j, hj, z, hz, he⟩
  · have := one_count n hn
    have := hmax 1 (one_mem n)
    omega
  · have h1 := grows hz
    have h2 := mono (show j + 1 ≤ n by omega) z
    have h3 := hmax z (persists (by omega) hz)
    omega
