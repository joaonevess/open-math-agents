import OMAReductions.R_Erdos951_erdos_951_R1_H2_R1

open Filter
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R1_H2_R1.H1 := by
  intro h a ha
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (h a ha)
  rw [eventually_atTop]
  refine ⟨(N0 : ℝ), fun x hx => ?_⟩
  have hN : N0 ≤ ⌊x⌋₊ := Nat.le_floor hx
  obtain ⟨f, hf1, hf2⟩ := hN0 ⌊x⌋₊ hN
  have hlt : ∀ i ∈ {i : ℕ | a i ≤ x}, a i < (⌊x⌋₊ : ℝ) + 1 :=
    fun i hi => lt_of_le_of_lt hi (Nat.lt_floor_add_one x)
  have hsub : {i : ℕ | a i ≤ x} ⊆ {i : ℕ | a i < (⌊x⌋₊ : ℝ) + 1} := hlt
  have := Set.ncard_le_ncard_of_injOn f (s := {i : ℕ | a i ≤ x})
    (t := ((Nat.primesLE ⌊x⌋₊ : Finset ℕ) : Set ℕ))
    (fun i hi => by simpa using hf1 i (hlt i hi)) (hf2.mono hsub)
  rw [Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting] at this
  exact this
