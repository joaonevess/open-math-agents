import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R1

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2_H2_R1.H1 := by
  intro h n hn
  have hlt : n.nth Nat.Prime < (n + 1).nth Nat.Prime :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  have h1 := h n hn
  obtain ⟨g, hg⟩ : ∃ g, (n + 1).nth Nat.Prime = n.nth Nat.Prime + g + 1 :=
    ⟨(n + 1).nth Nat.Prime - n.nth Nat.Prime - 1, by omega⟩
  rw [hg] at h1 ⊢
  have hsub : n.nth Nat.Prime + g + 1 - n.nth Nat.Prime - 1 = g := by omega
  rw [hsub] at h1
  have h1' : (g : ℝ) ^ 2 < 4 * (n.nth Nat.Prime : ℝ) := by exact_mod_cast h1
  push_cast
  have hp0 : (0 : ℝ) ≤ (n.nth Nat.Prime : ℝ) := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hp0
  have hs0 := Real.sqrt_nonneg (n.nth Nat.Prime : ℝ)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hg2 : (g : ℝ) < 2 * Real.sqrt (n.nth Nat.Prime : ℝ) := by nlinarith
  have : Real.sqrt ((n.nth Nat.Prime : ℝ) + g + 1) < Real.sqrt (n.nth Nat.Prime : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith
