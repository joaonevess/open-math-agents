import OMAReductions.R_wpc_omv_conjecture_R1

namespace A5OMV

open Filter

theorem key {α : Type*} (P : α → (ℕ → ℕ) → Prop)
    (h : ∀ k : ℕ, ¬ ∃ (alg : α) (T : ℕ → ℕ) (N₀ : ℕ),
      (∀ n : ℕ, N₀ ≤ n → (T n : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) ∧ P alg T) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ (alg : α) (T : ℕ → ℕ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) ∧ P alg T := by
  rintro ε hε ⟨alg, T, C, _hC, hT, hP⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hδ : 0 < ε - 1 / ((k : ℝ) + 1) := by linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - 1 / ((k : ℝ) + 1))) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop C)
  refine h k ⟨alg, T, max N 1, fun n hn => ?_, hP⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := hT n (by omega)
  have h2 : C ≤ (n : ℝ) ^ (ε - 1 / ((k : ℝ) + 1)) := hN n hnN
  have h3 : (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) =
      (n : ℝ) ^ (ε - 1 / ((k : ℝ) + 1)) * (n : ℝ) ^ (3 - ε) := by
    rw [← Real.rpow_add hnpos]
    congr 1
    ring
  rw [h3]
  have h4 : 0 ≤ (n : ℝ) ^ (3 - ε) := Real.rpow_nonneg hnpos.le _
  nlinarith

end A5OMV

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro h
  exact A5OMV.key (fun a T => OMA.S_wpc_omv_conjecture.SolvesOMvInTime a T) h
