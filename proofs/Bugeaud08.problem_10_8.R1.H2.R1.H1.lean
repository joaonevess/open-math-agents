import OMAReductions.R_Bugeaud08_problem_10_8_R1_H2_R1

namespace A9Bugeaud08

theorem dist_add_int (x : ℝ) (z : ℤ) : distToNearestInt (x + z) = distToNearestInt x := by
  unfold distToNearestInt
  rw [round_add_intCast]
  push_cast
  ring_nf

end A9Bugeaud08

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_R1_H2_R1.H1 := by
  intro h ξ p hp ⟨ε, hε, hεq⟩
  set ξ' := Int.fract ξ with hξ'
  have hd : ∀ q : ℕ, distToNearestInt (q * ξ') = distToNearestInt (q * ξ) := by
    intro q
    have : (q : ℝ) * ξ = q * ξ' + ((q * ⌊ξ⌋ : ℤ) : ℝ) := by
      rw [hξ', Int.fract]; push_cast; ring
    rw [this, A9Bugeaud08.dist_add_int]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : (0 : ℕ) < k := by exact_mod_cast hkpos
    omega
  have hkε : 1 < (k : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hk; linarith
  have hH := h ξ' p (Int.fract_nonneg ξ) (Int.fract_lt_one ξ) hp
    ⟨k, hk1, fun q hq => by
      rw [hd q]
      have := hεq q hq
      nlinarith⟩
  set T := {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧ x = q * padicNorm p q * distToNearestInt (q * ξ)} with hT
  have hnonneg : ∀ x ∈ T, 0 ≤ x := by
    rintro x ⟨q, _, rfl⟩
    have h1 : (0 : ℝ) ≤ ((padicNorm p q : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonneg _
    have h2 := distToNearestInt_nonneg ((q : ℝ) * ξ)
    positivity
  have hne : T.Nonempty := ⟨_, 1, le_rfl, rfl⟩
  have hbdd : BddBelow T := ⟨0, hnonneg⟩
  apply le_antisymm
  · by_contra hcon
    push_neg at hcon
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / sInf T)
    have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by
      have : (0 : ℕ) < m := by exact_mod_cast hmpos
      omega
    obtain ⟨q, hq, hlt⟩ := hH m hm1
    rw [hd q] at hlt
    have hmem : (q : ℝ) * ((padicNorm p q : ℚ) : ℝ) * distToNearestInt (q * ξ) ∈ T :=
      ⟨q, hq, by push_cast; rfl⟩
    have hle := csInf_le hbdd hmem
    rw [div_lt_iff₀ hcon] at hm
    nlinarith
  · exact le_csInf hne hnonneg
