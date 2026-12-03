import OMAStatements.S_mo_435206

namespace ZetaAux
open OMA.S_mo_435206

lemma a_eq (n : ℕ) : a 1 0 (fun _ => false) n = (n : ℝ) + 1 := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    simp only [a, ih]
    split_ifs <;> push_cast <;> ring

lemma sum_aux (N : ℕ) : ∑ i ∈ Finset.range N, (((i : ℕ) : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma avg_eq (N : ℕ) (hN : 0 < N) : average 1 0 (fun _ => false) N = ((N : ℝ) + 1) / 2 := by
  unfold average
  simp only [a_eq, sum_aux]
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_435206.main := by
  rintro ⟨F, hF⟩
  have h := hF 0 1 0 ⟨le_refl _, zero_le_one, zero_le_one, le_refl _, le_refl _⟩ (fun _ => false)
    ⟨fun _ _ => rfl, fun h => absurd h zero_ne_one⟩
  have h2 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) / 2) Filter.atTop (nhds (F 0 1 0)) :=
    h.congr' (by
      filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      exact ZetaAux.avg_eq N hN)
  have h3 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) / 2) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num : (0:ℝ) < 2)
  exact not_tendsto_nhds_of_tendsto_atTop h3 _ h2
