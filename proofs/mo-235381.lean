import OMAStatements.S_mo_235381

namespace ZetaAux

open MeasureTheory
open scoped BoundedContinuousFunction

lemma sq_cs {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (h2 : HasCompactSupport u) :
    HasCompactSupport (fun x => u x ^ 2) := by
  have h : (fun x => u x ^ 2) = u * u := by
    funext x
    simp [sq]
  rw [h]
  exact h2.mul_left

lemma sq_int {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : u ∈ OMA.S_mo_235381.tests n) : Continuous u ∧ HasCompactSupport u ∧
      Integrable (fun x => u x ^ 2) ∧ (∫ x, u x ^ 2) = 1 := by
  obtain ⟨h1, h2, h3⟩ := hu
  have hc : Continuous u := h1.continuous
  exact ⟨hc, h2, (hc.pow 2).integrable_of_hasCompactSupport (sq_cs u h2), h3⟩

lemma integ_mul {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : u ∈ OMA.S_mo_235381.tests n) : Integrable (fun x => V x * u x ^ 2) := by
  obtain ⟨hc, hs, _, _⟩ := sq_int u hu
  refine (V.continuous.mul (hc.pow 2)).integrable_of_hasCompactSupport ?_
  exact (sq_cs u hs).mul_left

lemma Q_le {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : u ∈ OMA.S_mo_235381.tests n) :
    (∫ x, V x * u x ^ 2) ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
  obtain ⟨_, _, hi, h1⟩ := sq_int u hu
  have hV := integ_mul V u hu
  have hW := integ_mul W u hu
  have h2 : (∫ x, V x * u x ^ 2) - (∫ x, W x * u x ^ 2) ≤ ‖V - W‖ := by
    rw [← integral_sub hV hW]
    calc (∫ x, (V x * u x ^ 2 - W x * u x ^ 2))
        ≤ ∫ x, ‖V - W‖ * u x ^ 2 := by
          refine integral_mono (hV.sub hW) (hi.const_mul _) fun x => ?_
          have hb : (V - W) x ≤ ‖V - W‖ :=
            le_trans (le_abs_self _) (by simpa using BoundedContinuousFunction.norm_coe_le_norm (V - W) x)
          have : (V - W) x = V x - W x := rfl
          rw [← sub_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = ‖V - W‖ := by rw [integral_const_mul, h1, mul_one]
  linarith

lemma Q_ge {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : u ∈ OMA.S_mo_235381.tests n) :
    -‖V‖ ≤ (∫ x, V x * u x ^ 2) := by
  obtain ⟨_, _, hi, h1⟩ := sq_int u hu
  have hV := integ_mul V u hu
  calc -‖V‖ = ∫ x, (-‖V‖) * u x ^ 2 := by rw [integral_const_mul, h1, mul_one]
    _ ≤ ∫ x, V x * u x ^ 2 := by
        refine integral_mono (hi.const_mul _) hV fun x => ?_
        have hb : -‖V‖ ≤ V x := by
          have := BoundedContinuousFunction.norm_coe_le_norm V x
          rw [Real.norm_eq_abs] at this
          linarith [neg_abs_le (V x)]
        exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

lemma ground_le {n : ℕ} (hne : (OMA.S_mo_235381.tests n).Nonempty)
    (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    OMA.S_mo_235381.ground n V ≤ OMA.S_mo_235381.ground n W + ‖V - W‖ := by
  have bdd : BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' OMA.S_mo_235381.tests n) := by
    refine ⟨-‖V‖, ?_⟩
    rintro r ⟨u, hu, rfl⟩
    have := Q_ge V u hu
    have h0 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    simp only
    linarith
  have : OMA.S_mo_235381.ground n V - ‖V - W‖ ≤ OMA.S_mo_235381.ground n W := by
    refine le_csInf (hne.image _) ?_
    rintro r ⟨u, hu, rfl⟩
    have h1 : OMA.S_mo_235381.ground n V ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2 :=
      csInf_le bdd ⟨u, hu, rfl⟩
    have h2 := Q_le V W u hu
    simp only
    linarith
  linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hne V W
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have := ZetaAux.ground_le hne V W
    linarith
  · have := ZetaAux.ground_le hne W V
    rw [norm_sub_rev] at this
    linarith
