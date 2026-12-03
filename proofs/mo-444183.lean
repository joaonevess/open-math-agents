import OMAStatements.S_mo_444183

namespace ZetaAux

open Filter MeasureTheory
open scoped ContDiff

lemma hd (x : ℝ) : HasDerivAt (fun x : ℝ => ((Real.exp x : ℝ) : ℂ)) ((Real.exp x : ℝ) : ℂ) x :=
  (Real.hasDerivAt_exp x).ofReal_comp

lemma deriv_eq : deriv (fun x : ℝ => ((Real.exp x : ℝ) : ℂ)) = fun x : ℝ => ((Real.exp x : ℝ) : ℂ) := by
  funext x; exact (hd x).deriv

end ZetaAux

open Filter MeasureTheory
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444183.main) := by
  intro h
  have hsm : ContDiff ℝ ∞ (fun x : ℝ => ((Real.exp x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  have := h (fun _ => 0) (fun x : ℝ => ((Real.exp x : ℝ) : ℂ)) (-1) contDiff_const hsm
    tendsto_const_nhds tendsto_const_nhds
    (fun h0 => by
      have := congrFun h0 0
      simp at this)
    (by
      intro x
      rw [ZetaAux.deriv_eq, ZetaAux.deriv_eq]
      simp)
    (by norm_num)
  have h2 : IntegrableOn (fun x : ℝ => ‖((Real.exp x : ℝ) : ℂ)‖ ^ 2) (Set.Ioi 0) := this.integrableOn
  have h3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0) := by
    refine h2.mono' (aestronglyMeasurable_const) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), norm_one]
    have : (1:ℝ) ≤ Real.exp x := Real.one_le_exp (le_of_lt hx)
    nlinarith
  rw [integrableOn_const_iff] at h3
  simp at h3
