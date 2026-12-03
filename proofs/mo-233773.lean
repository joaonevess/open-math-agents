import OMAStatements.S_mo_233773
import Mathlib

open OMA.S_mo_233773 Finset

theorem OMA.solution : type_of% @OMA.S_mo_233773.main := by
  intro S A _ _ γ r P π v hγ0 hγ1 hP0 hP1 hπ hev hv
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ s, ∃ a, 0 < π s a := by
      intro s
      by_contra h
      push Not at h
      have h1 : ∑ a, π s a ≤ 0 :=
        Finset.sum_nonpos (fun a _ => h a)
      linarith [hπ.2 s]
    exact ⟨fun s => (this s).choose, fun s => (this s).choose_spec⟩
  · intro d hd s
    have hsum : ∑ a, π s a * (v s - actionValue γ r P v s a) = 0 := by
      have : ∑ a, π s a * (v s - actionValue γ r P v s a) =
          v s * ∑ a, π s a - ∑ a, π s a * actionValue γ r P v s a := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [this, hπ.2 s, ← hev s]
      ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hπ.1 s a) (sub_nonneg.2 (hv s a)))).1 hsum (d s) (Finset.mem_univ _)
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h (hd s).ne'
    · linarith
  · intro η w hη hw s
    obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ (fun s => w s - v s)
      ⟨s, Finset.mem_univ s⟩
    have step : ∀ x, w x - v x ≤ γ * (w s0 - v s0) := by
      intro x
      have e2 : ∑ a, η x a * actionValue γ r P v x a ≤ v x := by
        calc ∑ a, η x a * actionValue γ r P v x a ≤ ∑ a, η x a * v x :=
              Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hv x a) (hη.1 x a))
          _ = v x := by rw [← Finset.sum_mul, hη.2 x, one_mul]
      have e3 : ∀ a, actionValue γ r P w x a - actionValue γ r P v x a ≤ γ * (w s0 - v s0) := by
        intro a
        have h1 : ∑ s', P x a s' * (w s' - v s') ≤ ∑ s', P x a s' * (w s0 - v s0) :=
          Finset.sum_le_sum (fun s' _ =>
            mul_le_mul_of_nonneg_left (hs0 s' (Finset.mem_univ _)) (hP0 x a s'))
        rw [← Finset.sum_mul, hP1 x a, one_mul] at h1
        have h2 : actionValue γ r P w x a - actionValue γ r P v x a =
            γ * ∑ s', P x a s' * (w s' - v s') := by
          simp only [actionValue, mul_sub, Finset.sum_sub_distrib]
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 hγ0
      have e4 : ∑ a, η x a * actionValue γ r P w x a - ∑ a, η x a * actionValue γ r P v x a ≤
          γ * (w s0 - v s0) := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ a, (η x a * actionValue γ r P w x a - η x a * actionValue γ r P v x a)
            = ∑ a, η x a * (actionValue γ r P w x a - actionValue γ r P v x a) :=
              Finset.sum_congr rfl (fun a _ => by ring)
          _ ≤ ∑ a, η x a * (γ * (w s0 - v s0)) :=
              Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (e3 a) (hη.1 x a))
          _ = γ * (w s0 - v s0) := by rw [← Finset.sum_mul, hη.2 x, one_mul]
      have := hw x
      linarith
    have hM := step s0
    have hM0 : w s0 - v s0 ≤ 0 := by nlinarith
    have := hs0 s (Finset.mem_univ _)
    linarith
