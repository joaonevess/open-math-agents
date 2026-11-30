import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1

open Finset Filter
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R2_H2_R1.H1 := by
  intro a P F hmono h
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp h
  rw [eventually_atTop]
  refine ⟨max (Y0 : ℝ) 0, fun x hx hex => ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hxY : (Y0 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  obtain ⟨b, hxb, hb1, hb2⟩ : ∃ b : ℝ, x < b ∧ b ≤ (⌊x⌋₊ : ℝ) + 1 ∧ ∀ i, x < a i → b ≤ a i := by
    by_cases hex2 : ∃ i, x < a i
    · classical
      have hi0 : x < a (Nat.find hex2) := Nat.find_spec hex2
      refine ⟨min (a (Nat.find hex2)) ((⌊x⌋₊ : ℝ) + 1), lt_min hi0 (Nat.lt_floor_add_one x),
        min_le_right _ _, fun i hi => ?_⟩
      exact le_trans (min_le_left _ _) (hmono.monotone (Nat.find_min' hex2 hi))
    · push_neg at hex2
      exact ⟨(⌊x⌋₊ : ℝ) + 1, Nat.lt_floor_add_one x, le_rfl,
        fun i hi => absurd hi (not_lt.mpr (hex2 i))⟩
  obtain ⟨y, hxy, hyb⟩ := exists_rat_btwn hxb
  have hset : {i : ℕ | a i ≤ (y : ℝ)} = {i : ℕ | a i ≤ x} := by
    ext i
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hi
      by_contra hc
      push_neg at hc
      have := hb2 i hc
      linarith
    · intro hi
      linarith
  have hfloor : ⌊(y : ℝ)⌋₊ = ⌊x⌋₊ := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨le_trans (Nat.floor_le hx0) hxy.le, lt_of_lt_of_le hyb hb1⟩
  have hyY : Y0 ≤ y := by
    have : (Y0 : ℝ) ≤ (y : ℝ) := le_trans hxY hxy.le
    exact_mod_cast this
  have key := hY0 y hyY
  rw [hset, hfloor] at key
  obtain ⟨i, hi1, hi2⟩ := hex
  exact key ⟨i, by linarith, hi2⟩
