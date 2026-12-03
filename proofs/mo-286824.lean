import OMAStatements.S_mo_286824

open MeasureTheory OMA.S_mo_286824

namespace ZetaAux
lemma slice_eq (μ : ℝ) (h0 : 0 ≤ μ) (h2 : μ ≤ 2) : sliceDensity μ = 1 - |μ - 1| := by
  have hset : {y : ℝ | y ∈ Set.Icc 0 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, x + y = μ} =
      Set.Icc (max 0 (μ - 1)) (min 1 μ) := by
    ext y
    show (y ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, x + y = μ) ↔
      y ∈ Set.Icc (max 0 (μ - 1)) (min 1 μ)
    simp only [Set.mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hy0, hy1⟩, x, ⟨hx0, hx1⟩, hxy⟩
      refine ⟨⟨hy0, by linarith⟩, hy1, by linarith⟩
    · rintro ⟨⟨hy0, hy1⟩, hy2, hy3⟩
      exact ⟨⟨hy0, hy2⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩
  unfold sliceDensity
  rw [hset, Real.volume_real_Icc_of_le]
  · rcases le_total μ 1 with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_right h, max_eq_left (by linarith)]
      try ring
    · rw [abs_of_nonneg (by linarith), min_eq_left h, max_eq_right (by linarith)]
      try ring
  · simp only [max_le_iff, le_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
end ZetaAux


theorem OMA.solution : type_of% @OMA.S_mo_286824.main := by
  refine ⟨fun x y => by simp, ?_⟩
  intro hd
  have hev : sliceDensity =ᶠ[nhds 1] fun μ => 1 - |μ - 1| := by
    have : Set.Icc (0:ℝ) 2 ∈ nhds (1:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [this] with μ hμ
    exact ZetaAux.slice_eq μ hμ.1 hμ.2
  have h1 : DifferentiableAt ℝ (fun μ : ℝ => 1 - |μ - 1|) 1 := hd.congr_of_eventuallyEq hev.symm
  have h2 : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) 1 := by
    have := (differentiableAt_const (1:ℝ)).sub h1
    simpa using this
  have h2' : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) (0 + 1) := by simpa using h2
  have h3 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have := h2'.comp (0 : ℝ) (show DifferentiableAt ℝ (fun t : ℝ => t + 1) 0 by fun_prop)
    have e : (fun t : ℝ => |t|) = (fun μ : ℝ => |μ - 1|) ∘ fun t => t + 1 := by
      funext t
      simp
    rw [e]
    exact this
  exact not_differentiableAt_abs_zero h3
