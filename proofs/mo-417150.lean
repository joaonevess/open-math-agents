import OMAStatements.S_mo_417150

open Filter Topology

namespace ZetaAux
open OMA.S_mo_417150

theorem newton_step (f : ℝ → ℝ) (r : ℝ) (hf : ContDiff ℝ 2 f) (hr : f r = 0)
    (hd : deriv f r ≠ 0) :
    ∃ K > 0, ∃ ρ > 0, ∀ x, |x - r| < ρ → |correction f x - r| ≤ K * |x - r| ^ 2 := by
  have hf2 : ContDiff ℝ (1 + 1) f := by
    rwa [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf2).2.2
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨L, t, ht, hL⟩ := hf1.contDiffAt.exists_lipschitzOnWith (x := r)
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hcont : ContinuousAt (deriv f) r := hf1.continuous.continuousAt
  have hm : 0 < |deriv f r| / 2 := by positivity
  obtain ⟨ρ₂, hρ₂, hcl⟩ := Metric.continuousAt_iff.1 hcont (|deriv f r| / 2) hm
  set m := |deriv f r| / 2 with hmdef
  refine ⟨(max L 1 : ℝ) / m, by positivity, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro x hx
  have hx1 : |x - r| < ρ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x - r| < ρ₂ := lt_of_lt_of_le hx (min_le_right _ _)
  have hxb : x ∈ Metric.ball r ρ₁ := by rw [Metric.mem_ball, Real.dist_eq]; exact hx1
  have hfx : m ≤ |deriv f x| := by
    have := hcl (by rw [Real.dist_eq]; exact hx2)
    rw [Real.dist_eq] at this
    have h3 : |deriv f r| - |deriv f x| ≤ |deriv f x - deriv f r| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hfx0 : deriv f x ≠ 0 := by
    intro h; rw [h, abs_zero] at hfx; linarith
  -- mean value estimate
  set g : ℝ → ℝ := fun s => f s - deriv f x * s with hg
  have hgd : ∀ s, HasDerivAt g (deriv f s - deriv f x) s := by
    intro s
    have h1 := (hdiff s).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => deriv f x * y) (deriv f x) s := by
      simpa using (hasDerivAt_id s).const_mul (deriv f x)
    exact h1.sub h2
  have hseg : ∀ s ∈ Set.uIcc x r, |s - x| ≤ |x - r| ∧ s ∈ t := by
    intro s hs
    have h1 : |s - x| ≤ |x - r| := by
      have := Set.abs_sub_left_of_mem_uIcc hs
      rwa [abs_sub_comm r x] at this
    refine ⟨h1, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have := Set.abs_sub_right_of_mem_uIcc hs
    rw [abs_sub_comm r s, abs_sub_comm r x] at this
    linarith
  have hmvt : ‖g r - g x‖ ≤ (L * |x - r|) * ‖r - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun s => deriv f s - deriv f x)
      (s := Set.uIcc x r) (C := L * |x - r|) (fun s _ => (hgd s).hasDerivWithinAt) ?_ (convex_uIcc x r)
      Set.left_mem_uIcc Set.right_mem_uIcc
    intro s hs
    obtain ⟨h1, h2⟩ := hseg s hs
    have := hL.dist_le_mul s h2 x (hball hxb)
    rw [Real.dist_eq, Real.dist_eq] at this
    rw [Real.norm_eq_abs]
    calc |deriv f s - deriv f x| ≤ L * |s - x| := this
      _ ≤ L * |x - r| := by
        apply mul_le_mul_of_nonneg_left h1 L.coe_nonneg
  have hfr : f r = 0 := hr
  have hmv : |(deriv f x) * (x - r) - f x| ≤ L * |x - r| ^ 2 := by
    have h1 : g r - g x = f r - deriv f x * r - (f x - deriv f x * x) := rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm r x, mul_assoc, ← sq] at hmvt
    have h2 : g r - g x = deriv f x * (x - r) - f x := by rw [h1, hfr]; ring
    rw [h2] at hmvt
    calc _ ≤ _ := hmvt
      _ = _ := by ring
  have hpos : 0 < |deriv f x| := lt_of_lt_of_le hm hfx
  have hcorr : correction f x - r = (deriv f x * (x - r) - f x) / deriv f x := by
    unfold correction
    field_simp
    ring
  rw [hcorr, abs_div]
  rw [div_le_iff₀ hpos]
  calc |(deriv f x) * (x - r) - f x| ≤ L * |x - r| ^ 2 := hmv
    _ ≤ (max (L : ℝ) 1 / m * |x - r| ^ 2) * |deriv f x| := by
      have h3 : (L : ℝ) ≤ max (L : ℝ) 1 := le_max_left _ _
      have h4 : (max (L : ℝ) 1) ≤ max (L : ℝ) 1 / m * |deriv f x| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        exact mul_le_mul_of_nonneg_left hfx (le_trans zero_le_one (le_max_right _ _))
      have h5 : 0 ≤ |x - r| ^ 2 := by positivity
      calc (L : ℝ) * |x - r| ^ 2 ≤ max (L : ℝ) 1 * |x - r| ^ 2 := mul_le_mul_of_nonneg_right h3 h5
        _ ≤ (max (L : ℝ) 1 / m * |deriv f x|) * |x - r| ^ 2 := mul_le_mul_of_nonneg_right h4 h5
        _ = _ := by ring

theorem final : ∀ (f : ℝ → ℝ) (r : ℝ),
    ContDiff ℝ 2 f → f r = 0 → deriv f r ≠ 0 →
    ∃ C > 0, ∃ δ > 0, ∀ x : ℝ, |x - r| < δ →
      |update f x - r| ≤ C * |x - r| ^ 8 ∧
      |update f x - r| ≤ |x - r| / 2 := by
  intro f r hf hr hd
  obtain ⟨K, hK, ρ, hρ, hstep⟩ := newton_step f r hf hr hd
  refine ⟨K ^ 7, by positivity, min ρ (1 / (2 * K)), lt_min hρ (by positivity), ?_⟩
  intro x hx
  have half : ∀ y, |y - r| < min ρ (1 / (2 * K)) →
      |correction f y - r| ≤ K * |y - r| ^ 2 ∧ |correction f y - r| ≤ |y - r| / 2 := by
    intro y hy
    have h1 := hstep y (lt_of_lt_of_le hy (min_le_left _ _))
    have h2 : |y - r| < 1 / (2 * K) := lt_of_lt_of_le hy (min_le_right _ _)
    refine ⟨h1, ?_⟩
    have h3 : K * |y - r| < 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h2; linarith
    calc |correction f y - r| ≤ K * |y - r| ^ 2 := h1
      _ = (K * |y - r|) * |y - r| := by ring
      _ ≤ (1 / 2) * |y - r| := mul_le_mul_of_nonneg_right h3.le (abs_nonneg _)
      _ = |y - r| / 2 := by ring
  have shrink : ∀ y, |y - r| < min ρ (1 / (2 * K)) →
      |correction f y - r| < min ρ (1 / (2 * K)) := by
    intro y hy
    have := (half y hy).2
    have h0 : 0 ≤ |y - r| := abs_nonneg _
    linarith
  obtain ⟨a1, b1⟩ := half x hx
  have hx1 := shrink x hx
  obtain ⟨a2, b2⟩ := half _ hx1
  have hx2 := shrink _ hx1
  obtain ⟨a3, b3⟩ := half _ hx2
  have hu : update f x = correction f (correction f (correction f x)) := rfl
  rw [hu]
  have e0 : 0 ≤ |x - r| := abs_nonneg _
  have e1 : 0 ≤ |correction f x - r| := abs_nonneg _
  have e2 : 0 ≤ |correction f (correction f x) - r| := abs_nonneg _
  have e3 : 0 ≤ |correction f (correction f (correction f x)) - r| := abs_nonneg _
  have c2 : |correction f (correction f x) - r| ≤ K ^ 3 * |x - r| ^ 4 :=
    calc _ ≤ K * |correction f x - r| ^ 2 := a2
      _ ≤ K * (K * |x - r| ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e1 a1 2) hK.le
      _ = K ^ 3 * |x - r| ^ 4 := by ring
  refine ⟨?_, by linarith⟩
  calc _ ≤ K * |correction f (correction f x) - r| ^ 2 := a3
    _ ≤ K * (K ^ 3 * |x - r| ^ 4) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e2 c2 2) hK.le
    _ = K ^ 7 * |x - r| ^ 8 := by ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_417150.main := ZetaAux.final
