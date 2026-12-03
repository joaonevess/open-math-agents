import OMAStatements.S_mo_489897

namespace ZetaAux489897

open OMA.S_mo_489897

theorem sat_graph {R : Type*} [CommRing R] [IsDomain R] (s : R) : Saturated (graph s) := by
  intro c hc v hv
  have hv' : c * v.2 = s * (c * v.1) := hv
  show v.2 = s * v.1
  apply mul_left_cancel₀ hc
  rw [hv']
  ring

theorem sectionCoeff_ne_zero (i : Fin 3) : sectionCoeff i ≠ 0 := by
  unfold sectionCoeff
  split_ifs
  · exact one_ne_zero
  · exact MvPolynomial.X_ne_zero _

theorem inf_bot {R : Type*} [CommRing R] [IsDomain R] (s : R) (hs : s ≠ 0) :
    graph (0 : R) ⊓ graph s = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hv
  have h1' : v.2 = 0 * v.1 := h1
  have h2' : v.2 = s * v.1 := h2
  have : s * v.1 = 0 := by rw [← h2', h1']; ring
  have hv1 : v.1 = 0 := (mul_eq_zero.mp this).resolve_left hs
  have hv2 : v.2 = 0 := by rw [h1', hv1]; ring
  exact Prod.ext hv1 hv2

theorem sectionCoeff_one : sectionCoeff 1 = MvPolynomial.X ⟨0, by decide⟩ := by
  unfold sectionCoeff
  rw [dif_neg (by decide)]

end ZetaAux489897

theorem OMA.solution : type_of% @OMA.S_mo_489897.main := by
  refine ⟨fun i => ⟨ZetaAux489897.sat_graph _, ZetaAux489897.sat_graph _,
    ZetaAux489897.inf_bot _ (ZetaAux489897.sectionCoeff_ne_zero i)⟩, ?_⟩
  intro hsat
  have hmem : ((OMA.S_mo_489897.sectionCoeff 1 : OMA.S_mo_489897.Chart 1) • ((0 : OMA.S_mo_489897.Chart 1), (1 : OMA.S_mo_489897.Chart 1))) ∈
      OMA.S_mo_489897.graph (0 : OMA.S_mo_489897.Chart 1) ⊔
        OMA.S_mo_489897.graph (OMA.S_mo_489897.sectionCoeff 1) := by
    rw [Submodule.mem_sup]
    refine ⟨(-1, 0), ?_, (1, OMA.S_mo_489897.sectionCoeff 1), ?_, ?_⟩
    · show (0 : OMA.S_mo_489897.Chart 1) = 0 * (-1)
      ring
    · show OMA.S_mo_489897.sectionCoeff 1 = OMA.S_mo_489897.sectionCoeff 1 * 1
      ring
    · ext <;> simp
  have h := hsat _ (ZetaAux489897.sectionCoeff_ne_zero 1) _ hmem
  rw [Submodule.mem_sup] at h
  obtain ⟨y, hy, z, hz, hyz⟩ := h
  have hy' : y.2 = 0 * y.1 := hy
  have hz' : z.2 = OMA.S_mo_489897.sectionCoeff 1 * z.1 := hz
  have h2 : y.2 + z.2 = 1 := by
    have := congrArg Prod.snd hyz
    simpa using this
  rw [hy', hz', ZetaAux489897.sectionCoeff_one] at h2
  have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h2
  simp at this
