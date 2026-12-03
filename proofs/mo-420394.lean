import OMAStatements.S_mo_420394

namespace A5Aux

theorem exists_functional (n : ℕ) (hn : 0 < n) (S : Set (Fin n → ℝ)) (hS : Convex ℝ S)
    (h0 : (0 : Fin n → ℝ) ∉ S) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ s ∈ S, 0 ≤ f s := by
  by_cases hne : S.Nonempty
  · by_cases hint : (interior S).Nonempty
    · have hx : (0 : Fin n → ℝ) ∉ interior S := fun h => h0 (interior_subset h)
      obtain ⟨f, hf0, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point hS hx hint
      refine ⟨-(f : (Fin n → ℝ) →ₗ[ℝ] ℝ), ?_, ?_⟩
      · intro h
        apply hf0
        refine ContinuousLinearMap.ext (fun v => ?_)
        have := LinearMap.congr_fun h v
        simpa using this
      · intro s hs
        have := hf s hs
        simp only [map_zero] at this
        simpa using this
    · have hspan : affineSpan ℝ S ≠ ⊤ := by
        intro h
        exact hint (hS.interior_nonempty_iff_affineSpan_eq_top.mpr h)
      have hdir : (affineSpan ℝ S).direction < ⊤ := by
        refine lt_top_iff_ne_top.mpr ?_
        intro h
        apply hspan
        exact (AffineSubspace.direction_eq_top_iff_of_nonempty
          (by obtain ⟨s, hs⟩ := hne; exact ⟨s, subset_affineSpan ℝ S hs⟩)).mp h
      obtain ⟨f, hf0, hfker⟩ := Submodule.exists_le_ker_of_lt_top _ hdir
      obtain ⟨s0, hs0⟩ := hne
      have hconst : ∀ s ∈ S, f s = f s0 := by
        intro s hs
        have hmem : s -ᵥ s0 ∈ (affineSpan ℝ S).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hs) (subset_affineSpan ℝ S hs0)
        have := hfker hmem
        rw [LinearMap.mem_ker] at this
        simpa [sub_eq_zero] using this
      by_cases hc : 0 ≤ f s0
      · exact ⟨f, hf0, fun s hs => by rw [hconst s hs]; exact hc⟩
      · refine ⟨-f, ?_, fun s hs => ?_⟩
        · intro h
          apply hf0
          refine LinearMap.ext (fun v => ?_)
          have := LinearMap.congr_fun h v
          simpa using this
        · simp only [LinearMap.neg_apply]
          rw [hconst s hs]; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨LinearMap.proj ⟨0, hn⟩, ?_, by simp⟩
    intro h
    have := LinearMap.congr_fun h (Pi.single ⟨0, hn⟩ 1)
    simp at this

end A5Aux

theorem OMA.solution : type_of% @OMA.S_mo_420394.main := by
  intro n hn C D hCc hDc hCv hDv hdisj
  set S : Set (Fin n → ℝ) := {v | ∃ c ∈ C, ∃ d ∈ D, v = c - d} with hSdef
  have hSconv : Convex ℝ S := by
    rintro _ ⟨c1, hc1, d1, hd1, rfl⟩ _ ⟨c2, hc2, d2, hd2, rfl⟩ a b ha hb hab
    refine ⟨a • c1 + b • c2, hCv hc1 hc2 ha hb hab, a • d1 + b • d2, hDv hd1 hd2 ha hb hab, ?_⟩
    simp only [smul_sub]
    abel
  have h0 : (0 : Fin n → ℝ) ∉ S := by
    rintro ⟨c, hc, d, hd, h⟩
    have : c = d := sub_eq_zero.mp h.symm
    exact Set.disjoint_left.mp hdisj hc (this ▸ hd)
  obtain ⟨f, hf0, hf⟩ := A5Aux.exists_functional n hn S hSconv h0
  set a : Fin n → ℝ := fun i => f (fun j => if i = j then 1 else 0) with ha
  have hfv : ∀ v, f v = dotProduct a v := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ v]
    simp [map_sum, dotProduct, ha, mul_comm]
  refine ⟨a, ?_, ?_⟩
  · intro h
    apply hf0
    refine LinearMap.ext (fun v => ?_)
    rw [hfv v, h]
    simp
  · intro c hc d hd
    have := hf (c - d) ⟨c, hc, d, hd, rfl⟩
    rw [hfv, dotProduct_sub] at this
    linarith

