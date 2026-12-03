import OMAStatements.S_mo_78416

namespace ZetaAux

theorem span_iff {G V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (N : ℕ) (hN : Module.finrank ℂ V = N) (v : G → V) :
    Submodule.span ℂ (Set.range v) = ⊤ ↔
      ∃ g : Fin N → G, (Matrix.gram ℂ (fun i => v (g i))).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ (Set.range v)
    have hbtop : Submodule.span ℂ b = ⊤ := hbspan.trans h
    have hfin : Finite b := hbli.setFinite.to_subtype
    let bas : Module.Basis b ℂ V :=
      Module.Basis.mk hbli (by rw [Subtype.range_coe]; exact hbtop.ge)
    have hcard : Nat.card b = N := by
      rw [← Module.finrank_eq_nat_card_basis bas]; exact hN
    let e : b ≃ Fin N := Finite.equivFinOfCardEq hcard
    have hex : ∀ i : Fin N, ∃ gi : G, v gi = (e.symm i).1 := fun i => hbsub (e.symm i).2
    choose g hg using hex
    refine ⟨g, ?_⟩
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent]
    have : (fun i => v (g i)) = (fun x : b => x.1) ∘ e.symm := by
      ext1 i; simp [hg]
    rw [this]
    exact hbli.comp _ e.symm.injective
  · rintro ⟨g, hg⟩
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent] at hg
    have h1 : Submodule.span ℂ (Set.range fun i => v (g i)) = ⊤ :=
      hg.span_eq_top_of_card_eq_finrank' (by simp [hN])
    rw [eq_top_iff, ← h1]
    exact Submodule.span_mono (Set.range_comp_subset_range g v)

theorem span_equiv {G W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (e : W ≃ₗ[ℂ] V) (w : G → W) :
    Submodule.span ℂ (Set.range w) = ⊤ ↔ Submodule.span ℂ (Set.range fun g => e (w g)) = ⊤ := by
  have hr : (Set.range fun g => e (w g)) = (e : W →ₗ[ℂ] V) '' Set.range w := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image]
  exact Submodule.map_eq_top_iff.symm

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_78416.main := by
  intro n G _ _ _ _ ρ _ _ P _ _ _
  have hN : Module.finrank ℂ (EuclideanSpace ℂ (Fin n × Fin n)) = n * n := by simp
  have h := ZetaAux.span_iff (n * n) hN
    (fun g => OMA.S_mo_78416.coordinates n (OMA.S_mo_78416.orbit ρ P g))
  rw [← h]
  exact ZetaAux.span_equiv (OMA.S_mo_78416.coordinates n) (OMA.S_mo_78416.orbit ρ P)
