import OMAReductions.R_oeis_a072669_R1

namespace A5Twin

/-- A prime `n` with `n + 2` prime has no prime strictly between, hence the two are consecutive
members of `Nat.nth Nat.Prime`. -/
theorem nth_twin (n : ℕ) (hn : n.Prime) (hn2 : (n + 2).Prime) :
    ∃ k : ℕ, Nat.nth Nat.Prime k = n ∧ Nat.nth Nat.Prime (k + 1) = n + 2 := by
  have hnne : n ≠ 2 := by
    rintro rfl
    norm_num at hn2
  have hodd : Odd n := by
    rcases hn.eq_two_or_odd with h | h
    · exact absurd h hnne
    · exact Nat.odd_iff.mpr h
  have hn1 : ¬ (n + 1).Prime := by
    intro h
    have hle := h.two_le
    have hnle := hn.two_le
    obtain ⟨a, ha⟩ := hodd
    have hev : Even (n + 1) := ⟨a + 1, by omega⟩
    obtain ⟨b, hb⟩ := hev
    rcases h.eq_two_or_odd with h2 | ho
    · omega
    · have ho' : Odd (n + 1) := Nat.odd_iff.mpr ho
      obtain ⟨c, hc⟩ := ho'
      omega
  have hcount : Nat.count Nat.Prime (n + 2) = Nat.count Nat.Prime n + 1 := by
    have h1 : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 :=
      Nat.count_succ_eq_succ_count_iff.mpr hn
    have h2 : Nat.count Nat.Prime (n + 2) = Nat.count Nat.Prime (n + 1) := by
      have := Nat.count_succ_eq_count_iff.mpr hn1
      rwa [show n + 1 + 1 = n + 2 by omega] at this
    omega
  refine ⟨Nat.count Nat.Prime n, Nat.nth_count hn, ?_⟩
  rw [← hcount]
  exact Nat.nth_count hn2

end A5Twin

theorem OMA.solution : OMA.R_oeis_a072669_R1.H2 := fun n hn hn2 ↦ A5Twin.nth_twin n hn hn2
