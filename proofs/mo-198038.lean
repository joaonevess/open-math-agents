import OMAStatements.S_mo_198038

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_198038.main := by
  classical
  intro Ω _ μ _ A hA c d U V hU hV hV0
  have hcU : Integrable (fun x => c * U x) μ := hU.const_mul c
  have hdV : Integrable (fun x => d * V x) μ := hV.const_mul d
  have key : OMA.S_mo_198038.payoff μ A c d U V = ∫ ω in A, c * U ω - d * V ω ∂μ := by
    unfold OMA.S_mo_198038.payoff
    rw [integral_piecewise hA hcU.integrableOn hdV.integrableOn]
    have h1 := integral_add_compl hA hdV
    have h2 : ∫ ω, d * V ω ∂μ = 0 := by
      rw [integral_const_mul, hV0, mul_zero]
    rw [integral_sub hcU.integrableOn hdV.integrableOn]
    linarith
  refine ⟨key, ?_, ?_⟩
  · intro h
    rw [key, integral_sub hcU.integrableOn hdV.integrableOn, integral_const_mul,
      integral_const_mul, h]
    ring
  · intro Z z hZ hZi hmeas
    set B : Set Ω := {ω | z ≤ Z ω} with hB
    have hBm : MeasurableSet B := measurableSet_le measurable_const hZ
    have e1 := integral_inter_add_sdiff (μ := μ) (f := Z) (s := A) hBm hZi.integrableOn
    have e2 := integral_inter_add_sdiff (μ := μ) (f := Z) (s := B) hA hZi.integrableOn
    rw [Set.inter_comm B A] at e2
    have m1 := measureReal_inter_add_sdiff (μ := μ) (s := A) hBm
    have m2 := measureReal_inter_add_sdiff (μ := μ) (s := B) hA
    rw [Set.inter_comm B A] at m2
    have hmeq : μ.real (A \ B) = μ.real (B \ A) := by linarith
    have hAB : MeasurableSet (A \ B) := hA.diff hBm
    have hBA : MeasurableSet (B \ A) := hBm.diff hA
    have i1 : ∫ ω in A \ B, Z ω ∂μ ≤ ∫ ω in A \ B, z ∂μ := by
      apply setIntegral_mono_on hZi.integrableOn (integrableOn_const (by simp)) hAB
      intro ω hω
      have : ¬ z ≤ Z ω := hω.2
      exact (not_le.mp this).le
    have i2 : ∫ ω in B \ A, z ∂μ ≤ ∫ ω in B \ A, Z ω ∂μ := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) hZi.integrableOn hBA
      intro ω hω
      exact hω.1
    simp only [setIntegral_const, smul_eq_mul] at i1 i2
    rw [hmeq] at i1
    linarith

