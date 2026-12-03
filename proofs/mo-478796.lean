import OMAStatements.S_mo_478796

open MeasureTheory

namespace ZetaAux

lemma clamp_aux (r : ℝ) :
    0 ≤ r * max (-1) (min r 1) ∧ (r * max (-1) (min r 1) = 0 → r = 0) := by
  rcases lt_trichotomy r 0 with h | h | h
  · have h1 : max (-1) (min r 1) < 0 :=
      max_lt (by norm_num) (lt_of_le_of_lt (min_le_left _ _) h)
    exact ⟨(mul_pos_of_neg_of_neg h h1).le, fun h2 => absurd h2 (mul_pos_of_neg_of_neg h h1).ne'⟩
  · subst h; simp
  · have h1 : 0 < max (-1) (min r 1) := lt_max_of_lt_right (lt_min h one_pos)
    exact ⟨(mul_pos h h1).le, fun h2 => absurd h2 (mul_pos h h1).ne'⟩

lemma zero_of_orth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (g : Ω → ℝ)
    (hInt : ∀ h : Ω → ℝ, MemLp h 2 μ → Integrable (fun x => g x * h x) μ)
    (hOrth : ∀ h : Ω → ℝ, MemLp h 2 μ → ∫ x, g x * h x ∂μ = 0) :
    ∀ᵐ x ∂μ, g x = 0 := by
  have hk : ∀ k, ∀ᵐ x ∂μ, x ∈ spanningSets μ k → g x = 0 := by
    intro k
    set A := spanningSets μ k with hAdef
    have hA : MeasurableSet A := measurableSet_spanningSets μ k
    have hfin : μ A < ⊤ := measure_spanningSets_lt_top μ k
    haveI : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hfin⟩
    have h1 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 μ :=
      memLp_indicator_const 2 hA 1 (Or.inr hfin.ne)
    have hgA : IntegrableOn g A μ := by
      have := hInt _ h1
      have heq : (fun x => g x * A.indicator (fun _ => (1 : ℝ)) x) = A.indicator g := by
        ext x; by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
      rw [heq] at this
      exact (integrable_indicator_iff hA).mp this
    have hgm : AEStronglyMeasurable g (μ.restrict A) := hgA.aestronglyMeasurable
    set c : Ω → ℝ := fun x => max (-1) (min (g x) 1) with hc
    have hcm : AEStronglyMeasurable c (μ.restrict A) :=
      (show Continuous (fun r : ℝ => max (-1) (min r 1)) by fun_prop).comp_aestronglyMeasurable hgm
    have hcmem : MemLp (A.indicator c) 2 μ := by
      rw [memLp_indicator_iff_restrict hA]
      refine MemLp.of_bound hcm 1 ?_
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [hc, Real.norm_eq_abs, abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_right _ _)
    have hI := hInt _ hcmem
    have hz := hOrth _ hcmem
    have heq : (fun x => g x * A.indicator c x) = A.indicator (fun x => g x * c x) := by
      ext x; by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
    rw [heq] at hI hz
    have hnn : 0 ≤ A.indicator (fun x => g x * c x) := by
      intro x
      by_cases hx : x ∈ A
      · simp only [Set.indicator, hx, if_true, Pi.zero_apply]
        exact (clamp_aux (g x)).1
      · simp [Set.indicator, hx]
    have hae := (integral_eq_zero_iff_of_nonneg hnn hI).mp hz
    filter_upwards [hae] with x hx hxA
    simp only [Set.indicator, hxA, if_true, Pi.zero_apply] at hx
    exact (clamp_aux (g x)).2 hx
  filter_upwards [ae_all_iff.mpr hk] with x hx
  have hmem : x ∈ ⋃ k, spanningSets μ k := by rw [iUnion_spanningSets]; trivial
  obtain ⟨k, hk'⟩ := Set.mem_iUnion.mp hmem
  exact hx k hk'

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_478796.main := by
  intro Ω _ μ _ K f _ _ hInt
  constructor
  · intro hOrth y
    exact ZetaAux.zero_of_orth μ (fun x => K x y * f x)
      (fun h hh => hInt h hh y) (fun h hh => hOrth h hh y)
  · intro hy h hh y
    apply integral_eq_zero_of_ae
    filter_upwards [hy y] with x hx
    simp [hx]
