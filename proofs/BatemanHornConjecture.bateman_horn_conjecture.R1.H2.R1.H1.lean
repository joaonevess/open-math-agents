import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1

open Polynomial Filter BatemanHornConjecture
open scoped Topology

theorem OMA.solution : OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1.H1 := by
  intro h f hf hdeg
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : (0 : ℕ) < k := by exact_mod_cast hkpos
    omega
  have hkε : 1 < (k : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hk; linarith
  obtain ⟨M, hM⟩ := h f hf hdeg k hk1
  refine ⟨M, fun n hn => ?_⟩
  have key := hM M n le_rfl hn
  have hsub : Nat.primesBelow M ⊆ Nat.primesBelow n := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨by omega, hp.2⟩
  rw [Real.dist_eq, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  set X := ∑ p ∈ Nat.primesBelow n \ Nat.primesBelow M, ((OmegaP {f} p : ℝ) - 1) / p
  have hX := abs_nonneg X
  nlinarith
