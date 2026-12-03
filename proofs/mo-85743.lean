import OMAStatements.S_mo_85743

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85743.main) := by
  intro hmain
  -- the unipotent representation t ↦ ((x, y) ↦ (x, y + t x)) of the real line
  let π : ℝ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun t =>
    (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ + (t : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hπ : ∀ t v, π t v = (v.1, v.2 + (t : ℂ) * v.1) := by
    intro t v; simp [π]
  let f : ℝ → ℂ := fun t => (((1 + t ^ 2)⁻¹ : ℝ) : ℂ)
  let p : Seminorm ℂ (ℂ × ℂ) := (normSeminorm ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have hp : ∀ z, p z = ‖z.1‖ := fun z => rfl
  have hfn : ∀ t : ℝ, ‖f t‖ = (1 + t ^ 2)⁻¹ := by
    intro t
    simp only [f]
    rw [Complex.norm_of_nonneg (by positivity)]
  have hnorm1 : ∀ t : ℝ, p (f t • π t (1, 0)) = (1 + t ^ 2)⁻¹ := by
    intro t
    rw [hp, hπ]
    simp only [Prod.smul_fst, smul_eq_mul, mul_one, hfn]
  have hnorm2 : ∀ t : ℝ, ‖(f t • π t (1, 0)).2‖ = |t| * (1 + t ^ 2)⁻¹ := by
    intro t
    rw [hπ]
    simp only [Prod.smul_snd, smul_eq_mul, norm_mul, hfn, mul_one, zero_add, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  have hfd : ContDiff ℝ (⊤ : ℕ∞) f := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
      (contDiff_const.add (contDiff_id.pow 2)).inv (fun t => by positivity)
    exact Complex.ofRealCLM.contDiff.comp h1
  have hmain' := hmain π (fun v => by simp [hπ]) (fun s t v => by
      rw [hπ, hπ, hπ]; ext <;> simp; ring)
    (fun v => by
      have : (fun t : ℝ => π t v) = fun t : ℝ => (v.1, v.2 + (t : ℂ) * v.1) := funext fun t => hπ t v
      rw [this]
      exact contDiff_const.prodMk
        (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)))
    f hfd (1, 0) p
    (by
      intro h0
      have := congrArg (fun q : Seminorm ℂ (ℂ × ℂ) => q (1, 0)) h0
      simp [hp] at this)
    (by rw [show (⇑p) = fun z => ‖z.1‖ from funext hp]; exact continuous_norm.comp continuous_fst)
    (by
      have : (fun t : ℝ => p (f t • π t (1, 0))) = fun t => (1 + t ^ 2)⁻¹ := funext hnorm1
      rw [this]
      exact integrable_inv_one_add_sq)
  have h2 := (ContinuousLinearMap.snd ℂ ℂ ℂ).integrable_comp hmain'
  have h3 : Integrable (fun t : ℝ => ‖(f t • π t (1, 0)).2‖) := h2.norm
  simp only [hnorm2] at h3
  have h5 : IntegrableOn (fun t : ℝ => (2 : ℝ)⁻¹ * t⁻¹) (Set.Ioi 1) := by
    refine Integrable.mono' (h3.integrableOn) ?_ ?_
    · exact (measurable_inv.const_mul _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := by linarith
      rw [Real.norm_of_nonneg (by positivity), abs_of_pos ht0]
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
  have h6 : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioi 1) := by
    refine (Integrable.const_mul h5 2).congr (Filter.Eventually.of_forall fun t => ?_)
    show 2 * ((2 : ℝ)⁻¹ * t⁻¹) = t⁻¹
    rw [← mul_assoc, mul_inv_cancel₀ (two_ne_zero), one_mul]
  exact not_integrableOn_Ioi_inv h6
