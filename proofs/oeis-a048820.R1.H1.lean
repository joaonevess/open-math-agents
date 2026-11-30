import OMAReductions.R_oeis_a048820_R1
import Mathlib

open Set in
theorem OMA.solution : OMA.R_oeis_a048820_R1.H1 := by
  intro f hf
  obtain ⟨hc, -, -, hsym, hhalf⟩ := hf
  have e12 : f (1 / 2) = 1 / 2 := by
    have := hsym (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at this
    linarith
  have e13 : f (1 / 3) = 1 / 4 := by
    have := hhalf (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e12]; norm_num
  have e23 : f (2 / 3) = 3 / 4 := by
    have := hsym (1 / 3) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e13]; norm_num
  have e25 : f (2 / 5) = 3 / 8 := by
    have := hhalf (2 / 3) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e23]; norm_num
  have e27 : f (2 / 7) = 3 / 16 := by
    have := hhalf (2 / 5) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e25]; norm_num
  have e57 : f (5 / 7) = 13 / 16 := by
    have := hsym (2 / 7) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e27]; norm_num
  have e512 : f (5 / 12) = 13 / 32 := by
    have := hhalf (5 / 7) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e57]; norm_num
  have e14 : f (1 / 4) = 1 / 8 := by
    have := hhalf (1 / 3) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e13]; norm_num
  have e34 : f (3 / 4) = 7 / 8 := by
    have := hsym (1 / 4) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e14]; norm_num
  have e37 : f (3 / 7) = 7 / 16 := by
    have := hhalf (3 / 4) ⟨by norm_num, by norm_num⟩
    norm_num at this
    rw [this, e34]; norm_num
  have hcont : ContinuousOn (fun x => f x - x) (Icc (5 / 12 : ℝ) (3 / 7)) :=
    (hc.mono (Icc_subset_Icc (by norm_num) (by norm_num))).sub continuousOn_id
  have hivt := intermediate_value_Ioo (by norm_num : (5 / 12 : ℝ) ≤ 3 / 7) hcont
  have h0 : (0 : ℝ) ∈ Ioo ((fun x => f x - x) (5 / 12)) ((fun x => f x - x) (3 / 7)) := by
    simp only [e512, e37, mem_Ioo]
    norm_num
  obtain ⟨x, hx, hfx⟩ := hivt h0
  exact ⟨x, hx, by simpa [sub_eq_zero] using hfx⟩
