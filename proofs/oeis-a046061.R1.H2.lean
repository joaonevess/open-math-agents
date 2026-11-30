import OMAReductions.R_oeis_a046061_R1

namespace A9MP

theorem sigma_mul_ge (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) :
    k * (∑ d ∈ n.divisors, d) + 1 ≤ ∑ d ∈ (n * k).divisors, d := by
  have hsub : insert 1 (n.divisors.image (fun d => d * k)) ⊆ (n * k).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.one_mem_divisors.mpr (by positivity)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.mul_dvd_mul_right hd.1 k, by positivity⟩
  have h1 : (1 : ℕ) ∉ n.divisors.image (fun d => d * k) := by
    intro h
    obtain ⟨d, hd, hdk⟩ := Finset.mem_image.mp h
    have : 0 < d := Nat.pos_of_mem_divisors hd
    nlinarith
  have hinj : Set.InjOn (fun d => d * k) (n.divisors : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right (by omega) hab
  calc k * (∑ d ∈ n.divisors, d) + 1
      = ∑ d ∈ insert 1 (n.divisors.image (fun d => d * k)), d := by
        rw [Finset.sum_insert h1, Finset.sum_image hinj, Finset.mul_sum]
        simp only [mul_comm]
        ring
    _ ≤ ∑ d ∈ (n * k).divisors, d := Finset.sum_le_sum_of_subset hsub

theorem dvd_eq {n m : ℕ} (hn : n ∈ OMA.S_oeis_a046061.multiperfect) (hm : m ∈ OMA.S_oeis_a046061.multiperfect) (h : n ∣ m) :
    n = m := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨hn0, hn6⟩ := hn
  obtain ⟨hm0, hm6⟩ := hm
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
  by_contra hne
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      simp at hne
    · exact h
  have := sigma_mul_ge n k hn0 hk2
  rw [hn6, hm6] at this
  nlinarith

theorem fin (B : ℕ) : {n : ℕ | n ∈ OMA.S_oeis_a046061.multiperfect ∧ ∀ p ∈ n.primeFactors, p ≤ B}.Finite := by
  set S := {n : ℕ | n ∈ OMA.S_oeis_a046061.multiperfect ∧ ∀ p ∈ n.primeFactors, p ≤ B} with hS
  let g : ℕ → (Fin (B + 1) → ℕ) := fun n i => n.factorization i
  have key : ∀ n ∈ S, ∀ m ∈ S, g n ≤ g m → n = m := by
    intro n hn m hm hle
    apply dvd_eq hn.1 hm.1
    have hn0 : n ≠ 0 := hn.1.1.ne'
    have hm0 : m ≠ 0 := hm.1.1.ne'
    rw [← Nat.factorization_le_iff_dvd hn0 hm0]
    intro p
    by_cases hp : p ≤ B
    · exact hle ⟨p, by omega⟩
    · have : n.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rw [Nat.support_factorization]
        intro hp'
        exact hp (hn.2 p hp')
      rw [this]; exact Nat.zero_le _
  have hanti : IsAntichain (· ≤ ·) (g '' S) := by
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩ hne hle
    exact hne (congrArg g (key n hn m hm hle))
  have hfin : (g '' S).Finite :=
    hanti.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)
  refine hfin.of_finite_image ?_
  intro n hn m hm h
  exact key n hn m hm (le_of_eq h)

end A9MP

theorem OMA.solution : OMA.R_oeis_a046061_R1.H2 := A9MP.fin
