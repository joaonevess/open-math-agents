import OMAStatements.S_mo_326711

namespace ZetaAux326711
open OMA.S_mo_326711

universe u v

lemma stab_eq {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) :
    commonStabilizer H x = MulAction.stabilizer G (tuplePoint H x) := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  simp only [commonStabilizer, Subgroup.mem_iInf, Subgroup.mem_comap]
  constructor
  · intro h
    funext i
    show (QuotientGroup.mk (g * x i) : G ⧸ H i) = QuotientGroup.mk (x i)
    rw [QuotientGroup.eq]
    have h1 : (x i)⁻¹ * g * x i ∈ H i := by simpa [MulAut.conj_symm_apply] using h i
    have h2 : ((g * x i)⁻¹ * x i) = ((x i)⁻¹ * g * x i)⁻¹ := by group
    rw [h2]; exact (H i).inv_mem h1
  · intro h i
    have h0 : (QuotientGroup.mk (g * x i) : G ⧸ H i) = QuotientGroup.mk (x i) := congrFun h i
    rw [QuotientGroup.eq] at h0
    have h2 : ((g * x i)⁻¹ * x i) = ((x i)⁻¹ * g * x i)⁻¹ := by group
    rw [h2] at h0
    have h3 := (H i).inv_mem h0
    rw [inv_inv] at h3
    simpa [MulAut.conj_symm_apply] using h3

theorem part1 (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ι : Type v) (H : ι → Subgroup G) (x : ι → G) :
    ∃ e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)),
        Continuous e ∧
        (∀ (g : G) (i : ι), (e (QuotientGroup.mk g)).val i = QuotientGroup.mk (g * x i)) ∧
        ∀ (g : G) (z : G ⧸ commonStabilizer H x), (e (g • z)).val = g • (e z).val := by
  let e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)) :=
    (Subgroup.quotientEquivOfEq (stab_eq H x)).trans
      (MulAction.orbitEquivQuotientStabilizer G (tuplePoint H x)).symm
  have e_mk : ∀ g : G, (e (QuotientGroup.mk g)).val = g • tuplePoint H x := by
    intro g
    simp only [e, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
    exact MulAction.orbitEquivQuotientStabilizer_symm_apply G (tuplePoint H x) g
  refine ⟨e, ?_, ?_, ?_⟩
  · refine ((QuotientGroup.isQuotientMap_mk _).continuous_iff).mpr ?_
    refine continuous_induced_rng.mpr ?_
    have : (Subtype.val ∘ (e ∘ QuotientGroup.mk) : G → (∀ i, G ⧸ H i)) =
        fun g => g • tuplePoint H x := by
      funext g
      exact e_mk g
    rw [this]
    refine continuous_pi fun i => ?_
    exact QuotientGroup.continuous_mk.comp (continuous_mul_right (x i))
  · intro g i
    rw [e_mk]
    rfl
  · intro g z
    induction z using QuotientGroup.induction_on with
    | H a =>
      have h1 : g • (QuotientGroup.mk a : G ⧸ commonStabilizer H x) = QuotientGroup.mk (g * a) := rfl
      rw [h1, e_mk, e_mk, mul_smul]

theorem part2 (G : Type u) [Group G] (H K : Subgroup G) :
    (∀ y : (G ⧸ H) × (G ⧸ K), y ∈ MulAction.orbit G (identityPair H K)) ↔
        ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  constructor
  · intro hy g
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp (hy (QuotientGroup.mk 1, QuotientGroup.mk g))
    have h1 : (QuotientGroup.mk (a * 1) : G ⧸ H) = QuotientGroup.mk 1 := congrArg Prod.fst ha
    have h2 : (QuotientGroup.mk (a * 1) : G ⧸ K) = QuotientGroup.mk g := congrArg Prod.snd ha
    rw [QuotientGroup.eq] at h1 h2
    simp only [mul_one, inv_mem_iff] at h1 h2
    exact ⟨a, h1, a⁻¹ * g, h2, by group⟩
  · intro hg y
    obtain ⟨y1, y2⟩ := y
    induction y1 using QuotientGroup.induction_on with
    | H a =>
    induction y2 using QuotientGroup.induction_on with
    | H b =>
    obtain ⟨h', hh', k', hk', hdec⟩ := hg (a⁻¹ * b)
    refine MulAction.mem_orbit_iff.mpr ⟨a * h', ?_⟩
    refine Prod.ext ?_ ?_
    · show (QuotientGroup.mk (a * h' * 1) : G ⧸ H) = QuotientGroup.mk a
      rw [QuotientGroup.eq]
      have : (a * h' * 1)⁻¹ * a = h'⁻¹ := by group
      rw [this]; exact H.inv_mem hh'
    · show (QuotientGroup.mk (a * h' * 1) : G ⧸ K) = QuotientGroup.mk b
      rw [QuotientGroup.eq]
      have : (a * h' * 1)⁻¹ * b = k' := by
        have hb : b = a * (h' * k') := by rw [hdec]; group
        rw [hb]; group
      rw [this]; exact hk'


theorem sol : type_of% @OMA.S_mo_326711.main :=
  ⟨fun G _ _ _ ι H x => part1 G ι H x, fun G _ H K => part2 G H K⟩

end ZetaAux326711

theorem OMA.solution : type_of% @OMA.S_mo_326711.main := ZetaAux326711.sol
