import OMAStatements.S_mo_251943

open OMA.S_mo_251943 MeasureTheory

namespace ZetaAux251943

theorem cont_dir (c : ℝ × ℝ → ℝ) (hc : ContDiff ℝ ⊤ c) (v : ℝ × ℝ) :
    Continuous (fun p => fderiv ℝ c p v) :=
  (hc.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasDeriv1 (c : ℝ × ℝ → ℝ) (hc : ContDiff ℝ ⊤ c) (x y : ℝ) :
    HasDerivAt (fun x => c (x, y)) (fderiv ℝ c (x, y) (1, 0)) x := by
  have hd : DifferentiableAt ℝ c (x, y) := (hc.differentiable (by simp)) (x, y)
  have hg : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hd.hasFDerivAt.comp_hasDerivAt x hg

theorem hasDeriv2 (c : ℝ × ℝ → ℝ) (hc : ContDiff ℝ ⊤ c) (x y : ℝ) :
    HasDerivAt (fun y => c (x, y)) (fderiv ℝ c (x, y) (0, 1)) y := by
  have hd : DifferentiableAt ℝ c (x, y) := (hc.differentiable (by simp)) (x, y)
  have hg : HasDerivAt (fun y : ℝ => (x, y)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hd.hasFDerivAt.comp_hasDerivAt y hg

theorem int1 (c : ℝ × ℝ → ℝ) (hc : ContDiff ℝ ⊤ c) (hp : PeriodicInBoth c) (y : ℝ) :
    ∫ x in (0 : ℝ)..1, fderiv ℝ c (x, y) (1, 0) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => c (x, y))
    (fun x _ => hasDeriv1 c hc x y)]
  · have := hp.1 0 y
    simp only [zero_add] at this
    simp [this]
  · exact ((cont_dir c hc (1, 0)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

theorem int2 (c : ℝ × ℝ → ℝ) (hc : ContDiff ℝ ⊤ c) (hp : PeriodicInBoth c) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, fderiv ℝ c (x, y) (0, 1) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => c (x, y))
    (fun y _ => hasDeriv2 c hc x y)]
  · have := hp.2 x 0
    simp only [zero_add] at this
    simp [this]
  · exact ((cont_dir c hc (0, 1)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

theorem swap (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y) = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y) := by
  apply intervalIntegral_intervalIntegral_swap
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have : IntegrableOn (Function.uncurry fun x y => F (x, y)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    apply ContinuousOn.integrableOn_compact hK
    have : (Function.uncurry fun x y => F (x, y)) = F := by
      funext p; rfl
    rw [this]
    exact hF.continuousOn
  refine this.mono_set ?_
  rw [Set.uIoc_of_le zero_le_one]
  exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

theorem no_curv : ¬ ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f → PeriodicInBoth f →
      ∃ a b : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
        PeriodicInBoth a ∧ PeriodicInBoth b ∧
          ∀ p, fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1) = f p := by
  intro h
  obtain ⟨a, b, ha, hb, hpa, hpb, hab⟩ := h (fun _ => 1) contDiff_const
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hA := cont_dir a ha (0, 1)
  have hB := cont_dir b hb (1, 0)
  -- for each y, the x-integral of A equals -1
  have hx : ∀ y : ℝ, ∫ x in (0 : ℝ)..1, fderiv ℝ a (x, y) (0, 1) = -1 := by
    intro y
    have e1 : ∫ x in (0 : ℝ)..1, (fderiv ℝ b (x, y) (1, 0) - fderiv ℝ a (x, y) (0, 1)) = 1 := by
      have : (fun x : ℝ => fderiv ℝ b (x, y) (1, 0) - fderiv ℝ a (x, y) (0, 1)) = fun _ => 1 := by
        funext x; exact hab (x, y)
      rw [this]; simp
    have iB : IntervalIntegrable (fun x : ℝ => fderiv ℝ b (x, y) (1, 0)) volume 0 1 :=
      (hB.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have iA : IntervalIntegrable (fun x : ℝ => fderiv ℝ a (x, y) (0, 1)) volume 0 1 :=
      (hA.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub iB iA, int1 b hb hpb y] at e1
    linarith
  have s := swap (fun p => fderiv ℝ a p (0, 1)) hA
  have l : ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, fderiv ℝ a (x, y) (0, 1) = -1 := by
    simp_rw [hx]; simp
  have r : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ a (x, y) (0, 1) = 0 := by
    simp_rw [int2 a ha hpa]; simp
  rw [r, l] at s
  norm_num at s

end ZetaAux251943

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251943.main) := ZetaAux251943.no_curv
