import OMAStatements.S_arxiv_1905_00721

namespace ZetaAux

open Filter Topology OMA.S_arxiv_1905_00721

theorem part_iter (d : ℕ) (hd : 1 ≤ d) (v : ℕ → ℝ) (h0 : (d : ℝ) + 1 ≤ v 0)
    (hv : ∀ k, v (k + 1) = ((d : ℝ) + 1) ^ 2 * v k / ((d : ℝ) + 1 + v k)) :
    Tendsto v atTop (𝓝 ((d : ℝ) * ((d : ℝ) + 1))) ∧
      Tendsto (fun k => harmonicDegree ((d : ℝ) + 1) (v k)) atTop (𝓝 (d : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ℝ := (d : ℝ) + 1 with ha
  set s : ℝ := (d : ℝ) * ((d : ℝ) + 1) with hs
  have ha2 : 2 ≤ a := by rw [ha]; linarith
  have has : a ^ 2 = a + s := by rw [ha, hs]; ring
  have hge : ∀ k, a ≤ v k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [hv k]
      have hpos : 0 < a + v k := by linarith
      rw [le_div_iff₀ hpos]
      nlinarith [mul_nonneg (sub_nonneg.2 ih) (sub_nonneg.2 ha2)]
  have hstep : ∀ k, |v (k + 1) - s| ≤ (1 / 2) * |v k - s| := by
    intro k
    have hpos : 0 < a + v k := by linarith [hge k]
    have e : v (k + 1) - s = a / (a + v k) * (v k - s) := by
      rw [hv k]
      field_simp
      nlinarith [has]
    rw [e, abs_mul, abs_of_pos (div_pos (by linarith) hpos)]
    have : a / (a + v k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith [hge k]
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hbound : ∀ k, |v k - s| ≤ (1 / 2) ^ k * |v 0 - s| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |v (k + 1) - s| ≤ (1 / 2) * |v k - s| := hstep k
        _ ≤ (1 / 2) * ((1 / 2) ^ k * |v 0 - s|) := by gcongr
        _ = (1 / 2) ^ (k + 1) * |v 0 - s| := by ring
  have hlim0 : Tendsto (fun k => |v k - s|) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => abs_nonneg _) hbound ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1:ℝ) / 2 < 1)).mul_const |v 0 - s|
    simpa using this
  have hlim : Tendsto v atTop (𝓝 s) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.dist_eq] using hlim0
  refine ⟨hlim, ?_⟩
  have h2 := (tendsto_const_nhds (x := a)).mul hlim |>.div
    ((tendsto_const_nhds (x := a)).add hlim) (by positivity)
  have e : a * s / (a + s) = (d : ℝ) := by
    have : a + s = a ^ 2 := has.symm
    rw [this, hs, ha]
    field_simp
  rw [e] at h2
  exact h2

theorem part_fact (d : ℕ) :
    (harmonicDegree (((d + 1).factorial : ℕ) : ℝ) ((d : ℝ) + 1) =
        (((d + 1).factorial : ℕ) : ℝ) / (1 + ((d.factorial : ℕ) : ℝ)) ∧
      (d : ℝ) ≤ (((d + 1).factorial : ℕ) : ℝ) / (1 + ((d.factorial : ℕ) : ℝ)) ∧
      (((d + 1).factorial : ℕ) : ℝ) / (1 + ((d.factorial : ℕ) : ℝ)) < (d : ℝ) + 1) := by
  have hF : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hdF : (d : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hfs : (((d + 1).factorial : ℕ) : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpos : 0 < 1 + (d.factorial : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold harmonicDegree
    rw [hfs]
    field_simp
    ring
  · rw [le_div_iff₀ hpos, hfs]
    nlinarith
  · rw [div_lt_iff₀ hpos, hfs]
    nlinarith

theorem part_ge (d : ℕ) (n v : ℝ) (hn : (d : ℝ) + 1 ≤ n) (hv : (d : ℝ) + 1 ≤ v) :
    ((d : ℝ) + 1) / 2 ≤ harmonicDegree n v := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpos : 0 < n + v := by linarith
  unfold harmonicDegree
  rw [div_le_div_iff₀ (by norm_num) hpos]
  nlinarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 hv),
    mul_nonneg (sub_nonneg.2 hn) (by linarith : (0:ℝ) ≤ (d:ℝ) + 1),
    mul_nonneg (sub_nonneg.2 hv) (by linarith : (0:ℝ) ≤ (d:ℝ) + 1)]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00721.main := by
  intro d hd
  exact ⟨fun v h0 hv => ZetaAux.part_iter d hd v h0 hv, ZetaAux.part_fact d,
    fun n v hn hv => ZetaAux.part_ge d n v hn hv⟩
