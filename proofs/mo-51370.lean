import OMAStatements.S_mo_51370

namespace ZetaAux
open Filter Topology

lemma q_hasDeriv (t : ℝ) : HasDerivAt (fun s : ℝ => (max 0 s)^2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 : (fun s : ℝ => (max 0 s)^2) =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [max_eq_left (le_of_lt (Set.mem_Iio.1 hs))]
    have h2 := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h1
    simpa [max_eq_left h.le] using h2
  · subst h
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h3 : (fun s : ℝ => s ^ 2) =o[nhds 0] fun s : ℝ => s := Asymptotics.isLittleO_pow_id (by norm_num)
    refine Asymptotics.IsBigO.trans_isLittleO ?_ h3
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun s => ?_)
    simp only [zero_add, max_self, mul_zero, sub_zero, smul_zero, one_mul, norm_pow, Real.norm_eq_abs]
    have h4 : max 0 s ^ 2 ≤ s ^ 2 := by
      rcases le_total 0 s with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h]; nlinarith [sq_nonneg s]
    rw [sq_abs]
    simpa [abs_of_nonneg (sq_nonneg (max 0 s))] using h4
  · have h1 : (fun s : ℝ => (max 0 s)^2) =ᶠ[nhds t] fun s => s^2 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [max_eq_right (le_of_lt (Set.mem_Ioi.1 hs))]
    have h2 := (hasDerivAt_pow 2 t).congr_of_eventuallyEq h1
    simpa [max_eq_right h.le, two_mul, pow_one] using h2


lemma q_contDiff : ContDiff ℝ 1 (fun s : ℝ => (max 0 s)^2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (q_hasDeriv t).differentiableAt, ?_⟩
  have h : deriv (fun s : ℝ => (max 0 s)^2) = fun t => 2 * max 0 t :=
    funext fun t => (q_hasDeriv t).deriv
  rw [h]
  exact continuous_const.mul (continuous_const.max continuous_id)

theorem main_t : ∀ ρ : ℝ, 0 < ρ →
      ∃ f : ℝ → ℝ,
        ContDiff ℝ 1 f ∧
        (∀ x : ℝ, ρ ≤ |x - 1| → f x = max 0 (1 - x)) ∧
        (∀ x : ℝ, |x - 1| < ρ →
          f x = (1 - x + ρ)^2 / (4 * ρ)) := by
  intro ρ hρ
  refine ⟨fun x => ((max 0 (1 - x + ρ))^2 - (max 0 (1 - x - ρ))^2) / (4 * ρ), ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ 1 (fun x : ℝ => 1 - x + ρ) := by fun_prop
    have h2 : ContDiff ℝ 1 (fun x : ℝ => 1 - x - ρ) := by fun_prop
    exact ((q_contDiff.comp h1).sub (q_contDiff.comp h2)).div_const _
  · intro x hx
    rcases le_abs'.1 hx with h | h
    · have e1 : max 0 (1 - x + ρ) = 1 - x + ρ := max_eq_right (by linarith)
      have e2 : max 0 (1 - x - ρ) = 1 - x - ρ := max_eq_right (by linarith)
      have e3 : max 0 (1 - x) = 1 - x := max_eq_right (by linarith)
      simp only [e1, e2, e3]
      field_simp
      ring
    · have e1 : max 0 (1 - x + ρ) = 0 := max_eq_left (by linarith)
      have e2 : max 0 (1 - x - ρ) = 0 := max_eq_left (by linarith)
      have e3 : max 0 (1 - x) = 0 := max_eq_left (by linarith)
      simp [e1, e2, e3]
  · intro x hx
    rw [abs_lt] at hx
    have e1 : max 0 (1 - x + ρ) = 1 - x + ρ := max_eq_right (by linarith)
    have e2 : max 0 (1 - x - ρ) = 0 := max_eq_left (by linarith)
    simp [e1, e2]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_51370.main := ZetaAux.main_t
