import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R1

open Manifold
open scoped ContDiff Manifold

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R1.H2 := by
  intro d e M _ _ _ _ _ embed hemb a ha ε hε
  let S : Subalgebra ℝ C(M, ℝ) :=
    { carrier := {f | ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℝ)) ∞ (f : M → ℝ)}
      mul_mem' := fun {f g} hf hg => by
        change ContMDiff _ _ _ (fun x => f x * g x)
        exact ContMDiff.smul hf hg
      add_mem' := fun {f g} hf hg => by
        change ContMDiff _ _ _ (fun x => f x + g x)
        exact ContMDiff.add hf hg
      algebraMap_mem' := fun r => by
        change ContMDiff _ _ _ (fun _ => r)
        exact contMDiff_const }
  have hsep : S.SeparatesPoints := by
    intro x y hxy
    have hne : embed x ≠ embed y := fun h => hxy (hemb.isEmbedding.injective h)
    obtain ⟨i, hi⟩ : ∃ i, embed x i ≠ embed y i := by
      by_contra hcon
      push Not at hcon
      exact hne (PiLp.ext hcon)
    let L : EuclideanSpace ℝ (Fin e) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcont : Continuous (fun z => L (embed z)) :=
      L.continuous.comp hemb.isEmbedding.continuous
    have hsm : ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun z => L (embed z)) :=
      (L.contMDiff).comp hemb.contMDiff
    refine ⟨fun z => L (embed z), ⟨⟨fun z => L (embed z), hcont⟩, hsm, rfl⟩, ?_⟩
    exact hi
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    S hsep a ha ε hε
  refine ⟨fun x => (g : C(M, ℝ)) x, g.2, fun x => ?_⟩
  have := hg x
  rw [Real.norm_eq_abs, abs_sub_comm] at this
  exact this
