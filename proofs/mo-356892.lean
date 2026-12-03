import OMAStatements.S_mo_356892

namespace ZetaAux356892
open OMA.S_mo_356892 Filter Set
open scoped Topology

lemma factor_pos (b : Bool) : 0 < factor b := by
  unfold factor; split_ifs <;> norm_num

lemma factor_le (b : Bool) : factor b ≤ 1 / 2 := by
  unfold factor; split_ifs <;> norm_num

lemma run_nonneg (choose : ℕ → Bool) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : 0 ≤ run choose r n := by
  induction n with
  | zero => simpa [run] using hr
  | succ n ih => simp only [run]; exact mul_nonneg (factor_pos _).le ih

lemma run_le (choose : ℕ → Bool) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    run choose r n ≤ r * (1 / 2) ^ n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    simp only [run, pow_succ]
    have h1 := run_nonneg choose r hr n
    have h2 := factor_le (choose n)
    have h3 := factor_pos (choose n)
    calc factor (choose n) * run choose r n ≤ (1 / 2) * run choose r n :=
          mul_le_mul_of_nonneg_right h2 h1
      _ ≤ (1 / 2) * (r * (1 / 2) ^ n) := by gcongr
      _ = r * ((1 / 2) ^ n * (1 / 2)) := by ring

lemma run_pos (choose : ℕ → Bool) (r : ℝ) (hr : 0 < r) (n : ℕ) : 0 < run choose r n := by
  induction n with
  | zero => simpa [run] using hr
  | succ n ih => simp only [run]; exact mul_pos (factor_pos _) ih

theorem sol : ∀ (choose : ℕ → Bool) (r : ℝ), r ∈ Icc 0 1 →
    (∀ n, run choose r n ∈ Icc 0 1) ∧
      Tendsto (run choose r) atTop (𝓝 0) ∧
      (0 < r → ∀ n, 0 < run choose r n) := by
  intro choose r ⟨hr0, hr1⟩
  refine ⟨fun n => ⟨run_nonneg choose r hr0 n, ?_⟩, ?_, fun hr n => run_pos choose r hr n⟩
  · calc run choose r n ≤ r * (1 / 2) ^ n := run_le choose r hr0 n
      _ ≤ 1 * 1 := by
        apply mul_le_mul hr1 (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num)
      _ = 1 := by norm_num
  · have : Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) atTop (𝓝 (r * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul r
    rw [mul_zero] at this
    exact squeeze_zero (fun n => run_nonneg choose r hr0 n) (fun n => run_le choose r hr0 n) this

end ZetaAux356892

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := ZetaAux356892.sol
