import OMAStatements.S_mo_432601

open scoped Topology
open Asymptotics Filter

namespace ZetaAux432601

theorem aux (n k : ℕ) :
    ∃ (f g : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (fun x => f x - g x) =o[𝓝 0] (fun x => ‖x‖ ^ k) ∧
      (∀ x, x ≠ 0 → f 0 < f x) ∧
      (∀ x, x ≠ 0 → g x < g 0) := by
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2) ^ (k + 1)) :=
    (contDiff_norm_sq ℝ).pow (k + 1)
  refine ⟨fun x => (‖x‖ ^ 2) ^ (k + 1), fun x => -((‖x‖ ^ 2) ^ (k + 1)), hf, hf.neg, ?_, ?_, ?_⟩
  · have h1 : (fun r : ℝ => r ^ (2 * (k + 1))) =o[𝓝 0] fun r : ℝ => r ^ k :=
      isLittleO_pow_pow (by omega)
    have h2 : Tendsto (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm (E := EuclideanSpace ℝ (Fin n))).tendsto 0
    have h3 := h1.comp_tendsto h2
    have h4 := h3.const_mul_left 2
    refine h4.congr_left ?_
    intro x
    simp only [Function.comp]
    rw [← pow_mul]
    ring
  · intro x hx
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp
    positivity
  · intro x hx
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp
    positivity

end ZetaAux432601

theorem OMA.solution : type_of% @OMA.S_mo_432601.main := fun n k => ZetaAux432601.aux n k
