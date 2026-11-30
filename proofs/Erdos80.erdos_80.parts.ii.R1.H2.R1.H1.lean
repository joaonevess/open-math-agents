import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1_H2_R1

open Erdos80 Filter SimpleGraph Asymptotics

theorem OMA.solution : OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1.H1 := by
  intro h c hc hc4
  obtain ⟨M, hM, hev⟩ := h c hc hc4
  apply IsBigO.of_bound ((M : ℝ) * Real.log 2)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨⟨G0, inst0, hG0⟩, hb⟩ := hn
  classical
  have hne : ({m | ∃ G : SimpleGraph (Fin n), Admissible c G ∧ bookNumber G = m} : Set ℕ).Nonempty := by
    refine ⟨_, G0, ?_, rfl⟩
    convert hG0
  obtain ⟨G, hadm, hbk⟩ := Nat.sInf_mem hne
  have hfn : f c n = bookNumber G := by rw [hbk]; rfl
  have hlt := hb G hadm
  have h1 : (n : ℝ) < (2 : ℝ) ^ (M * bookNumber G) := by exact_mod_cast hlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h2 := Real.log_lt_log hn0 h1
  rw [Real.log_pow] at h2
  push_cast at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1)),
    abs_of_nonneg (Nat.cast_nonneg _), hfn]
  linarith
