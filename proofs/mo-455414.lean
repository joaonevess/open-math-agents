import OMAStatements.S_mo_455414

namespace ZetaAux

theorem fnn_of_quot {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hG : Group.IsFinitelyPresented G) (hQ : Group.IsFinitelyPresented (G ⧸ N)) :
    N.IsFinitelyNormallyGenerated := by
  obtain ⟨n, φ, hφs, R, hRfin, hR⟩ := hG.out
  obtain ⟨m, ψ, hψs, S, hSfin, hS⟩ := hQ.out
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  choose g hg using fun j : Fin m => QuotientGroup.mk'_surjective N (ψ (FreeGroup.of j))
  let lam : FreeGroup (Fin m) →* G := FreeGroup.lift g
  have hlam : π.comp lam = ψ := by
    apply FreeGroup.ext_hom
    intro j
    simp [lam, π, hg j]
    exact hg j
  choose w hw using fun i : Fin n => hψs (π (φ (FreeGroup.of i)))
  let mu : FreeGroup (Fin n) →* FreeGroup (Fin m) := FreeGroup.lift w
  have hmu : ψ.comp mu = π.comp φ := by
    apply FreeGroup.ext_hom
    intro i
    simp [mu]
    exact hw i
  let T : Set G := (lam '' S) ∪ Set.range (fun i : Fin n => (φ (FreeGroup.of i))⁻¹ * lam (w i))
  have hTfin : T.Finite := (hSfin.image _).union (Set.finite_range _)
  refine ⟨T, hTfin, le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    intro t ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨i, rfl⟩
    · have : s ∈ ψ.ker := hS ▸ Subgroup.subset_normalClosure hs
      have h1 : ψ s = 1 := this
      have h2 : π (lam s) = ψ s := by rw [← hlam]; rfl
      show lam s ∈ N
      exact (QuotientGroup.eq_one_iff _).mp (h2.trans h1)
    · have h1 : π (lam (w i)) = ψ (w i) := by rw [← hlam]; rfl
      show (φ (FreeGroup.of i))⁻¹ * lam (w i) ∈ N
      refine (QuotientGroup.eq_one_iff _).mp ?_
      show π ((φ (FreeGroup.of i))⁻¹ * lam (w i)) = 1
      rw [map_mul, map_inv, h1, hw i]
      simp
  · intro x hx
    obtain ⟨u, rfl⟩ := hφs x
    let N' := Subgroup.normalClosure T
    let π' : G →* G ⧸ N' := QuotientGroup.mk' N'
    have hTN : ∀ t ∈ T, t ∈ N' := fun t ht => Subgroup.subset_normalClosure ht
    have hcomp : π'.comp φ = (π'.comp lam).comp mu := by
      apply FreeGroup.ext_hom
      intro i
      simp only [MonoidHom.comp_apply, mu, FreeGroup.lift_apply_of]
      have h0 : (φ (FreeGroup.of i))⁻¹ * lam (w i) ∈ N' :=
        hTN _ (Or.inr ⟨i, rfl⟩)
      have h2 : π' ((φ (FreeGroup.of i))⁻¹ * lam (w i)) = 1 := (QuotientGroup.eq_one_iff _).mpr h0
      rw [map_mul, map_inv] at h2
      exact inv_mul_eq_one.mp h2
    have hxN : φ u ∈ N := hx
    have hmem : mu u ∈ ψ.ker := by
      show ψ (mu u) = 1
      have : ψ (mu u) = π (φ u) := by rw [← MonoidHom.comp_apply ψ mu, hmu]; rfl
      rw [this]; exact (QuotientGroup.eq_one_iff _).mpr hxN
    rw [← hS] at hmem
    have hlamN : lam (mu u) ∈ N' := by
      have hle : Subgroup.normalClosure S ≤ N'.comap lam := by
        apply Subgroup.normalClosure_le_normal
        intro s hs
        exact hTN _ (Or.inl ⟨s, hs, rfl⟩)
      exact hle hmem
    have h3 : π' (φ u) = π' (lam (mu u)) := by
      have := congrArg (fun f => f u) hcomp
      exact this
    have h4 : π' (lam (mu u)) = 1 := (QuotientGroup.eq_one_iff _).mpr hlamN
    rw [h4] at h3
    exact (QuotientGroup.eq_one_iff _).mp h3

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_455414.main := by
  refine ⟨?_, ?_⟩
  · intro G _ N _ hG
    exact Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
  · intro G _ N _ hG
    constructor
    · intro hQ
      exact ZetaAux.fnn_of_quot N hG hQ
    · intro hN
      exact Group.IsFinitelyPresented.quotient N hN
