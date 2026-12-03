import OMAStatements.S_mo_253468

namespace ZetaAux

noncomputable def seq : ℕ → ℝ
  | 0 => 2
  | n + 1 => seq n - 1 / ((n : ℝ) + 1) * (4 * seq n ^ 3)

lemma seq_sq (n : ℕ) : (n : ℝ) + 1 ≤ seq n ^ 2 := by
  induction n with
  | zero => norm_num [seq]
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ha : 1 ≤ seq n ^ 2 / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn]; linarith
    have e : seq (n + 1) = seq n * (1 - 4 * (seq n ^ 2 / ((n : ℝ) + 1))) := by
      simp only [seq]; field_simp
    have h4 : 3 ≤ 4 * (seq n ^ 2 / ((n : ℝ) + 1)) - 1 := by linarith
    have h5 : 9 ≤ (1 - 4 * (seq n ^ 2 / ((n : ℝ) + 1))) ^ 2 := by nlinarith
    have h6 : seq (n + 1) ^ 2 = seq n ^ 2 * (1 - 4 * (seq n ^ 2 / ((n : ℝ) + 1))) ^ 2 := by
      rw [e]; ring
    have h7 : 0 ≤ seq n ^ 2 := sq_nonneg _
    push_cast
    rw [h6]
    nlinarith

lemma sub_ineq (a y : ℝ) : a ^ 4 + 4 * a ^ 3 * (y - a) ≤ y ^ 4 := by
  have h : y ^ 4 - a ^ 4 - 4 * a ^ 3 * (y - a) = (y - a) ^ 2 * ((y + a) ^ 2 + 2 * a ^ 2) := by ring
  nlinarith [mul_nonneg (sq_nonneg (y - a)) (add_nonneg (sq_nonneg (y + a))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg a)))]

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253468.main) := by
  intro h
  have hsum : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine this.congr fun n => ?_
    push_cast
    rw [one_div_pow]
  have hdiv : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1))
      Filter.atTop Filter.atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hanti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    simp only
    gcongr
  have hconv : ConvexOn ℝ Set.univ (fun y : ℝ => y ^ 4) := Even.convexOn_pow (by decide)
  have key := h (fun y : ℝ => y ^ 4) (fun n : ℕ => 1 / ((n : ℝ) + 1)) ZetaAux.seq 0
    hconv (fun y => by show (0 : ℝ) ^ 4 ≤ y ^ 4; rw [zero_pow (by norm_num)]; positivity)
    (fun y hy => by simpa using hy)
    (fun n => by show (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity) hanti hdiv hsum
    (fun n => ⟨4 * ZetaAux.seq n ^ 3, fun y => ZetaAux.sub_ineq _ _, by simp only [ZetaAux.seq]⟩)
  have hev := key.eventually (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at h1
  have h2 := ZetaAux.seq_sq N
  have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h4 : ZetaAux.seq N ^ 2 < 1 := by
    have := sq_abs (ZetaAux.seq N)
    nlinarith [abs_nonneg (ZetaAux.seq N)]
  linarith
