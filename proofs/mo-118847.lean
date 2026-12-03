import OMAStatements.S_mo_118847

namespace Z118847

open OMA.S_mo_118847

theorem integral_pow_one_sub (N : ℕ) :
    ∫ x : ℝ in (0 : ℝ)..1, ((1 - x) ^ N - 0) ^ 2 = 1 / (2 * (N : ℝ) + 1) := by
  have h1 : ∀ x : ℝ, ((1 - x) ^ N - 0) ^ 2 = (1 - x) ^ (2 * N) := by
    intro x; rw [sub_zero, ← pow_mul, mul_comm]
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (2 * N)) (1 : ℝ)]
  simp [integral_pow]
  
theorem mainproof : ∀ (T : ℝ), 0 < T →
    ¬ (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) →
          spatialL2 (fun x => g x - f x) < δ →
          ∀ t ∈ Set.Icc 0 T,
            spatialL2 (fun x => solution T g t x - solution T f t x) < ε) := by
  intro T hT H
  obtain ⟨δ, hδ, hg⟩ := H (fun _ => 0) continuousOn_const 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ ^ 2)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hgc : ContinuousOn (fun x : ℝ => (1 - x) ^ N) (Set.Icc 0 1) :=
    (by fun_prop : Continuous (fun x : ℝ => (1 - x) ^ N)).continuousOn
  have hsmall : spatialL2 (fun x => (1 - x) ^ N - (fun _ => (0:ℝ)) x) < δ := by
    unfold spatialL2
    rw [Real.sqrt_lt' hδ]
    simp only
    rw [integral_pow_one_sub N]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ2] at hN
    nlinarith
  have key := hg _ hgc hsmall T ⟨hT.le, le_rfl⟩
  unfold spatialL2 solution at key
  simp at key

end Z118847

theorem OMA.solution : type_of% @OMA.S_mo_118847.main := Z118847.mainproof
