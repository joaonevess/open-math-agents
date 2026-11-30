import OMAReductions.R_oeis_a369967_R1
import Mathlib

namespace A8A369967

theorem gen (S : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |5 * ((S N : ℕ) : ℤ) - 1 * ((N : ℕ) : ℤ)| < 5 * ((N : ℕ) : ℤ)) :
    Filter.Tendsto (fun N : ℕ => (S N : ℝ) / (N : ℝ)) Filter.atTop (nhds (1 / 5)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := h k
  refine ⟨N₀, fun N hN' => ?_⟩
  have h1 := hN N hN'
  have h1' : ((k : ℝ) + 1) * |5 * (S N : ℝ) - 1 * (N : ℝ)| < 5 * (N : ℝ) := by
    have := (Int.cast_lt (R := ℝ)).mpr h1
    push_cast at this
    exact this
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have habs := abs_nonneg (5 * (S N : ℝ) - 1 * (N : ℝ))
  have hNpos : (0 : ℝ) < N := by nlinarith
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk; linarith
  rw [Real.dist_eq]
  have e : (S N : ℝ) / N - 1 / 5 = (5 * (S N : ℝ) - 1 * (N : ℝ)) / (5 * N) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * N), div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left h1' hε, mul_nonneg (sub_nonneg.2 hk'.le) habs]

end A8A369967

theorem OMA.solution : OMA.R_oeis_a369967_R1.H1 :=
  fun h => A8A369967.gen (fun N => ∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n) h
