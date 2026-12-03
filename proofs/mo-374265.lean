import OMAStatements.S_mo_374265

open OMA.S_mo_374265 Complex Set Filter Topology

namespace ZAux

theorem S_eq : S = {z : ℂ | z.re = 0 ∧ |z.im| < 1} := by
  ext z
  simp only [S, Set.mem_ofPred_eq, sq, Complex.add_re, Complex.mul_re, Complex.one_re]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    rw [h0] at h
    rw [abs_lt]
    constructor <;> nlinarith
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    rw [h0]
    rw [abs_lt] at h
    nlinarith

theorem closure_eq : closure S = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
  apply Subset.antisymm
  · apply closure_minimal
    · rw [S_eq]
      intro z hz
      exact ⟨hz.1, hz.2.le⟩
    · have h1 : IsClosed {z : ℂ | z.re = 0} := isClosed_eq Complex.continuous_re continuous_const
      have h2 : IsClosed {z : ℂ | |z.im| ≤ 1} :=
        isClosed_le (Complex.continuous_im.abs) continuous_const
      exact h1.inter h2
  · rintro z ⟨h0, h1⟩
    have hT : Tendsto (fun c : ℝ => (c : ℂ) * z) (𝓝[<] (1:ℝ)) (𝓝 z) := by
      have : Tendsto (fun c : ℝ => (c : ℂ) * z) (𝓝 (1:ℝ)) (𝓝 ((1:ℝ) * z : ℂ)) := by
        exact ((Complex.continuous_ofReal.mul continuous_const).tendsto _)
      simpa using this.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hT
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with c hc
    rw [S_eq]
    refine ⟨by simp [h0], ?_⟩
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [abs_mul, abs_of_pos hc.1]
    nlinarith [hc.1, hc.2, abs_nonneg z.im]

end ZAux

theorem OMA.solution : type_of% @OMA.S_mo_374265.main := by
  have hc := ZAux.closure_eq
  refine ⟨isOpen_univ, ?_, ZAux.S_eq, hc, ?_, subset_univ _, ?_, ?_, ?_, ?_⟩
  · unfold F; fun_prop
  · rw [hc]
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {z : ℂ | z.re = 0} := isClosed_eq Complex.continuous_re continuous_const
      have h2 : IsClosed {z : ℂ | |z.im| ≤ 1} :=
        isClosed_le (Complex.continuous_im.abs) continuous_const
      exact h1.inter h2
    · apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset
      rintro z ⟨h0, h1⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [h0] at this
      simpa using this.trans (by simpa using h1)
  · rw [ZAux.S_eq]; simp
  · simp [u, F]
  · intro z hz
    rw [hc] at hz
    simp only [u, F, sq, Complex.mul_re]
    simp [hz.1]
    nlinarith [sq_nonneg z.im]
  · refine ⟨Complex.I / 2, ?_, ?_⟩
    · rw [ZAux.S_eq]
      simp
      norm_num
    · simp [u, F, sq]
