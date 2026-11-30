import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1
import Mathlib.Data.Set.Finite.List

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8b_R1.H2 := by
  intro d G _ e a hsurj hnc r hloc
  classical
  have hc : ∀ w : List (Fin d × Bool), ∃ p : FreeGroup (Fin d) × ℤ, w.length ≤ r →
      FreeGroup.lift e (p.1 * FreeGroup.mk w * p.1⁻¹ * (a ^ p.2)⁻¹) = 1 := by
    intro w
    by_cases hw : w.length ≤ r
    · obtain ⟨n, hn⟩ := hloc w hw
      obtain ⟨c, hc⟩ := isConj_iff.mp hn
      obtain ⟨h, rfl⟩ := hsurj c
      refine ⟨(h, n), fun _ => ?_⟩
      simp only [map_mul, map_inv, map_zpow, hc, mul_inv_cancel]
    · exact ⟨(1, 0), fun h => absurd h hw⟩
  choose p hp using hc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : List (Fin d × Bool) → FreeGroup (Fin d),
      ρ = fun w => (p w).1 * FreeGroup.mk w * (p w).1⁻¹ * (a ^ (p w).2)⁻¹ := ⟨_, rfl⟩
  have hS : (ρ '' {w | w.length ≤ r}).Finite :=
    (List.finite_length_le (Fin d × Bool) r).image ρ
  have hNker : Subgroup.normalClosure (ρ '' {w | w.length ≤ r}) ≤ (FreeGroup.lift e).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hρ]
    exact hp w hw
  refine ⟨Subgroup.normalClosure (ρ '' {w | w.length ≤ r}), inferInstance, ⟨_, hS, rfl⟩, ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := hnc
    obtain ⟨x', rfl⟩ := hsurj x
    obtain ⟨y', rfl⟩ := hsurj y
    refine ⟨QuotientGroup.mk' _ x', QuotientGroup.mk' _ y', fun h => hxy ?_⟩
    have := congrArg (QuotientGroup.lift _ (FreeGroup.lift e) hNker) h
    simpa using this
  · intro w hw
    refine ⟨(p w).2, isConj_iff.mpr ⟨QuotientGroup.mk' _ (p w).1, ?_⟩⟩
    have hmem : ρ w ∈ Subgroup.normalClosure (ρ '' {w | w.length ≤ r}) :=
      Subgroup.subset_normalClosure ⟨w, hw, rfl⟩
    have h1 : QuotientGroup.mk' (Subgroup.normalClosure (ρ '' {w | w.length ≤ r})) (ρ w) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    have h2 : ρ w = (p w).1 * FreeGroup.mk w * (p w).1⁻¹ * (a ^ (p w).2)⁻¹ := by rw [hρ]
    rw [h2] at h1
    simp only [map_mul, map_inv, map_zpow] at h1
    exact mul_inv_eq_one.mp h1
