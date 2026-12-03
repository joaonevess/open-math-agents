import OMAStatements.S_mo_289994
import Mathlib

open scoped NNReal
open Filter Topology

namespace ZetaAux289994

theorem fp_continuous {P Y : Type} [TopologicalSpace P] [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] (T : P → Y → Y) (K : ℝ≥0) (hK : K < 1)
    (hL : ∀ x, LipschitzWith K (T x)) (hc : ∀ y, Continuous fun x => T x y) :
    Continuous fun x => ContractingWith.fixedPoint (T x) (⟨hK, hL x⟩ : ContractingWith K (T x)) := by
  rw [continuous_iff_continuousAt]
  intro x'
  set fp : P → Y := fun x => ContractingWith.fixedPoint (T x) (⟨hK, hL x⟩ : ContractingWith K (T x))
    with hfp
  have hfix : ∀ x, T x (fp x) = fp x := fun x =>
    ContractingWith.fixedPoint_isFixedPt (⟨hK, hL x⟩ : ContractingWith K (T x))
  have hT : Tendsto (fun x => T x (fp x')) (𝓝 x') (𝓝 (T x' (fp x'))) :=
    (hc (fp x')).tendsto x'
  have h1 : Tendsto (fun x => dist (T x (fp x')) (T x' (fp x'))) (𝓝 x') (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hT)
  have h2 : Tendsto (fun x => dist (T x (fp x')) (T x' (fp x')) / (1 - K)) (𝓝 x') (𝓝 0) := by
    simpa using h1.div_const ((1 : ℝ) - K)
  have hle : ∀ x, dist (fp x) (fp x') ≤ dist (T x (fp x')) (T x' (fp x')) / (1 - K) := by
    intro x
    have hctr : ContractingWith K (T x) := ⟨hK, hL x⟩
    have := hctr.dist_le_of_fixedPoint (fp x') (hfix x)
    rw [dist_comm (fp x') (fp x)] at this
    have h3 : dist (fp x') (T x (fp x')) = dist (T x (fp x')) (T x' (fp x')) := by
      rw [dist_comm, hfix x']
    rw [h3] at this
    exact this
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun x => dist_nonneg) hle h2)

end ZetaAux289994

theorem OMA.solution : type_of% @OMA.S_mo_289994.main := by
  intro P Y _ _ _ T x₀ y₀ K r hK hr hfix hL hc
  have : Nonempty Y := ⟨y₀⟩
  set fp : P → Y := fun x => ContractingWith.fixedPoint (T x) (⟨hK, hL x⟩ : ContractingWith K (T x))
    with hfp
  have hcont : Continuous fp := ZetaAux289994.fp_continuous T K hK hL hc
  have hfpfix : ∀ x, T x (fp x) = fp x := fun x =>
    ContractingWith.fixedPoint_isFixedPt (⟨hK, hL x⟩ : ContractingWith K (T x))
  have huniq : ∀ x y, T x y = y → y = fp x := fun x y hy =>
    ContractingWith.fixedPoint_unique (⟨hK, hL x⟩ : ContractingWith K (T x)) hy
  have hx₀ : fp x₀ = y₀ := (huniq x₀ y₀ hfix).symm
  refine ⟨fp ⁻¹' Metric.ball y₀ r, Metric.isOpen_ball.preimage hcont, ?_, fun x => fp x.1,
    hcont.comp continuous_subtype_val, ?_⟩
  · simp [hx₀, hr]
  · intro x y
    constructor
    · rintro ⟨_, hy⟩
      exact huniq x.1 y hy
    · intro hy
      subst hy
      refine ⟨?_, hfpfix x.1⟩
      exact Metric.ball_subset_closedBall x.2
