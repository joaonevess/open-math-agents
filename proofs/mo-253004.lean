import OMAStatements.S_mo_253004

namespace ZetaAux
open MeasureTheory OMA.S_mo_253004

lemma hn1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top

lemma hn0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

lemma exists_bump : ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
    ψ 0 = 1 ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x, 2 ≤ |x| → ψ x = 0) ∧ 0 < ∫ x, ψ x := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun x => ⟨f.nonneg, f.le_one⟩, ?_, ?_⟩
  · exact f.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [f]))
  · intro x hx
    by_contra h
    have : x ∈ Function.support f := h
    rw [f.support_eq] at this
    simp [f] at this
    linarith
  · exact f.integral_pos

lemma core (p q : Measure ℝ) (hp : IsLocallyFiniteMeasure p) (hq : IsLocallyFiniteMeasure q) :
    ¬ ∀ φ, IsTest φ → pair p q φ = - deriv φ 0 := by
  intro h
  obtain ⟨ψ, hψ, hψc, hψ0, hψb, hψz, -⟩ := exists_bump
  have hKc : IsCompact (Metric.closedBall (0 : ℝ) 2) := isCompact_closedBall 0 2
  obtain ⟨k, hk⟩ := exists_nat_gt (p.real (Metric.closedBall (0 : ℝ) 2) + q.real (Metric.closedBall (0 : ℝ) 2))
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  let φ : ℝ → ℝ := fun x => ((1 / (k : ℝ)) * Real.sin (k * x)) * ψ x
  have hφt : IsTest φ := by
    refine ⟨?_, ?_⟩
    · exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul hψ
    · exact hψc.mul_left
  have hφ' : deriv φ 0 = 1 := by
    have hs : HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * 0) * k) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (k : ℝ)).sin
      simpa using this
    have hψd : HasDerivAt ψ (deriv ψ 0) 0 :=
      (hψ.differentiable hn0).differentiableAt.hasDerivAt
    have := ((hasDerivAt_const (0 : ℝ) (1 / (k : ℝ))).mul hs).mul hψd
    rw [show deriv φ 0 = _ from this.deriv]
    simp [hψ0]
    field_simp
  have hbound : ∀ x, ‖φ x‖ ≤ 1 / k := by
    intro x
    have h1 : |Real.sin (k * x)| ≤ 1 := Real.abs_sin_le_one _
    have h2 := hψb x
    have h3 : 0 < 1 / (k : ℝ) := by positivity
    have : 1 / (k : ℝ) * |Real.sin (k * x)| * ψ x ≤ 1 / k * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 h3.le) h2.2 h2.1 (by positivity)
    simpa [φ, abs_mul, abs_of_pos h3, abs_of_nonneg h2.1] using this
  have hzero : ∀ x, x ∉ Metric.closedBall (0 : ℝ) 2 → φ x = 0 := by
    intro x hx
    have : ψ x = 0 := by
      apply hψz
      simp [Metric.mem_closedBall] at hx
      exact le_of_lt hx
    simp [φ, this]
  have hint : ∀ μ : Measure ℝ, IsLocallyFiniteMeasure μ →
      ‖∫ x, φ x ∂μ‖ ≤ 1 / k * μ.real (Metric.closedBall (0 : ℝ) 2) := by
    intro μ hμ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact norm_setIntegral_le_of_norm_le_const hKc.measure_lt_top (fun x _ => hbound x)
  have key := h φ hφt
  rw [hφ'] at key
  unfold pair at key
  have h1 : ‖∫ x, φ x ∂p - ∫ x, φ x ∂q‖ = 1 := by rw [key]; simp
  have h2 := norm_sub_le (∫ x, φ x ∂p) (∫ x, φ x ∂q)
  have h3 := hint p hp
  have h4 := hint q hq
  have h5 : 1 / (k : ℝ) * (p.real (Metric.closedBall (0 : ℝ) 2) + q.real (Metric.closedBall (0 : ℝ) 2)) < 1 := by
    rw [one_div, inv_mul_lt_iff₀ hk0]
    linarith
  nlinarith

instance lf_add (μ ν : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    IsLocallyFiniteMeasure (μ + ν) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hsμ⟩ := μ.finiteAt_nhds x
  obtain ⟨t, ht, htν⟩ := ν.finiteAt_nhds x
  refine ⟨s ∩ t, Filter.inter_mem hs ht, ?_⟩
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (measure_mono Set.inter_subset_left) hsμ,
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) htν⟩

noncomputable def repM (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] : Rep where
  n := 1
  pos := fun k => if k = 1 then μ else 0
  neg := fun _ => 0
  pos_lf := fun k => by split_ifs <;> infer_instance
  neg_lf := fun _ => inferInstance

lemma act_repM (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (φ : ℝ → ℝ) :
    (repM μ).act φ = - ∫ x, deriv φ x ∂μ := by
  simp [Rep.act, pair, repM, Finset.sum_range_succ, iteratedDeriv_one]

lemma good (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (hμ : ∀ φ, IsTest φ → ∫ x, deriv φ x ∂μ = deriv φ 0) :
    MinimalOrder (repM μ) ∧ SummandsMinimal (repM μ) := by
  constructor
  · intro R'' hsame
    by_contra hn
    have hn0 : R''.n = 0 := by
      have : R''.n < (repM μ).n := not_le.1 hn
      simp [repM] at this
      exact this
    apply core (R''.pos 0) (R''.neg 0) (R''.pos_lf 0) (R''.neg_lf 0)
    intro φ hφ
    have := hsame φ hφ
    rw [act_repM, hμ φ hφ] at this
    simpa [Rep.act, hn0] using this
  · intro k hk1 hkn
    have hk : k = 1 := by simpa [repM] using le_antisymm hkn hk1
    subst hk
    rintro ⟨j, p, q, hj, hp, hq, hall⟩
    have hj0 : j = 0 := by omega
    subst hj0
    apply core p q hp hq
    intro φ hφ
    have := hall φ hφ
    simp [repM, pair, iteratedDeriv_one, hμ φ hφ] at this
    unfold pair
    linarith

end ZetaAux

open MeasureTheory ZetaAux OMA.S_mo_253004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro h
  have hdir : ∀ φ, IsTest φ → ∫ x, deriv φ x ∂(Measure.dirac (0 : ℝ)) = deriv φ 0 := by
    intro φ _
    exact integral_dirac _ _
  have hvol : ∀ φ, IsTest φ → ∫ x, deriv φ x ∂(Measure.dirac (0 : ℝ) + volume) = deriv φ 0 := by
    intro φ hφ
    have hd : Differentiable ℝ φ := hφ.1.differentiable hn0
    have hint : Integrable (deriv φ) volume :=
      (hφ.1.continuous_deriv hn1).integrable_of_hasCompactSupport hφ.2.deriv
    have hint' : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
    have h0 : ∫ x, deriv φ x = 0 :=
      integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (hd x).hasDerivAt) hint hint'
    have hintμ : ∀ μ : Measure ℝ, IsLocallyFiniteMeasure μ → Integrable (deriv φ) μ := fun μ _ =>
      (hφ.1.continuous_deriv hn1).integrable_of_hasCompactSupport hφ.2.deriv
    rw [integral_add_measure (hintμ _ inferInstance) hint, integral_dirac, h0, add_zero]
  have hmR := good (Measure.dirac (0 : ℝ)) hdir
  have hmR' := good (Measure.dirac (0 : ℝ) + volume) hvol
  have hsame : SameDist (repM (Measure.dirac (0 : ℝ))) (repM (Measure.dirac (0 : ℝ) + volume)) :=
    fun φ hφ => by rw [act_repM, act_repM, hdir φ hφ, hvol φ hφ]
  have hm := h (repM (Measure.dirac (0 : ℝ))) (repM (Measure.dirac (0 : ℝ) + volume))
    hmR.1 hmR.2 hmR'.1 hmR'.2 hsame 1 le_rfl
  obtain ⟨ψ, hψ, hψc, hψ0, hψb, hψz, hψint⟩ := exists_bump
  have hm1 := hm ψ ⟨hψ, hψc⟩
  have hi1 : Integrable ψ (Measure.dirac (0 : ℝ)) :=
    hψ.continuous.integrable_of_hasCompactSupport hψc
  have hi2 : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hψc
  change pair (Measure.dirac (0 : ℝ)) 0 ψ = pair (Measure.dirac (0 : ℝ) + volume) 0 ψ at hm1
  unfold pair at hm1
  rw [integral_zero_measure, sub_zero, sub_zero, integral_add_measure hi1 hi2, integral_dirac] at hm1
  linarith
