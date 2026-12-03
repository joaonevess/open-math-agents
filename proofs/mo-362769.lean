import OMAStatements.S_mo_362769
import Mathlib

open OMA.S_mo_362769

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362769.main) := by
  intro h
  have h1 := h 0 1 (by norm_num) ![0, 10, 2] (by intro j; fin_cases j <;> simp) 5 (by norm_num)
  have e1 : Function.update (![0, 10, 2] : Fin 3 → ℝ) 0 5 = ![5, 10, 2] := by
    ext j; fin_cases j <;> simp
  have e2 : Function.update (![0, 10, 2] : Fin 3 → ℝ) 0 1 = ![1, 10, 2] := by
    ext j; fin_cases j <;> simp
  rw [e1, e2] at h1
  have w1 : ¬ Wins ![5, 10, 2] 0 := by
    rintro ⟨_, hw⟩
    have := hw 1 (by decide)
    norm_num at this
  have w2 : ¬ Wins ![1, 10, 2] 0 := by
    rintro ⟨_, hw⟩
    have := hw 1 (by decide)
    norm_num at this
  have s1 : secondBid ![5, 10, 2] = 5 := by
    simp [secondBid]; norm_num
  have s2 : secondBid ![1, 10, 2] = 2 := by
    simp [secondBid]; norm_num
  simp only [utility, w1, w2, if_false, s1, s2] at h1
  norm_num at h1
