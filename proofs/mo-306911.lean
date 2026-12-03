import OMAStatements.S_mo_306911

open Filter Topology

namespace ZetaAux

theorem part_discrete_inj (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    Function.Injective (Ultrafilter.extend (stoneCechUnit : X → StoneCech X)) := by
  classical
  intro u v huv
  by_contra hne
  obtain ⟨s, hsu, hsv⟩ : ∃ s : Set X, s ∈ u ∧ s ∉ v := by
    by_contra hcon
    exact hne (Ultrafilter.eq_of_le (f := v) (g := u)
      (fun s hs => by_contra fun h => hcon ⟨s, hs, h⟩)).symm
  let φ : X → Bool := fun x => decide (x ∈ s)
  have hφ : Continuous φ := continuous_of_discreteTopology
  let ψ := stoneCechExtend hφ
  have hψ : Continuous ψ := continuous_stoneCechExtend hφ
  have hψu : ∀ x, ψ (stoneCechUnit x) = φ x := fun x => congr_fun (stoneCechExtend_extends hφ) x
  set c := Ultrafilter.extend (stoneCechUnit : X → StoneCech X) u with hc
  have hcv : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) v = c := huv.symm
  have h1 : (u.map stoneCechUnit : Filter (StoneCech X)) ≤ 𝓝 c :=
    ultrafilter_extend_eq_iff.1 hc.symm
  have h2 : (v.map stoneCechUnit : Filter (StoneCech X)) ≤ 𝓝 c :=
    ultrafilter_extend_eq_iff.1 hcv
  have t1 : Tendsto φ (u : Filter X) (𝓝 (ψ c)) := by
    have := (hψ.tendsto c).comp h1
    simpa [Function.comp_def, hψu] using this
  have t2 : Tendsto φ (v : Filter X) (𝓝 (ψ c)) := by
    have := (hψ.tendsto c).comp h2
    simpa [Function.comp_def, hψu] using this
  have e1 : ψ c = true := by
    have : Tendsto φ (u : Filter X) (pure true) := by
      rw [tendsto_pure]
      filter_upwards [hsu] with x hx
      simp [φ, hx]
    exact tendsto_nhds_unique t1 (this.mono_right (pure_le_nhds _))
  have e2 : ψ c = false := by
    have : Tendsto φ (v : Filter X) (pure false) := by
      rw [tendsto_pure]
      filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hsv] with x hx
      simpa [φ] using hx
    exact tendsto_nhds_unique t2 (this.mono_right (pure_le_nhds _))
  rw [e1] at e2
  exact absurd e2 (by decide)

theorem part_inj_discrete (X : Type*) [TopologicalSpace X]
    (h : Function.Injective (Ultrafilter.extend (stoneCechUnit : X → StoneCech X))) :
    DiscreteTopology X := by
  rw [discreteTopology_iff_nhds_ne]
  intro x
  by_contra hx
  have : (𝓝[≠] x).NeBot := ⟨hx⟩
  let u : Ultrafilter X := Ultrafilter.of (𝓝[≠] x)
  have hu : (u : Filter X) ≤ 𝓝[≠] x := Ultrafilter.of_le _
  have hu' : (u : Filter X) ≤ 𝓝 x := hu.trans nhdsWithin_le_nhds
  have e1 : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) u = stoneCechUnit x := by
    apply ultrafilter_extend_eq_iff.2
    rw [Ultrafilter.coe_map]
    exact (continuous_stoneCechUnit.tendsto x).mono_left hu'
  have e2 : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) (pure x) = stoneCechUnit x :=
    congr_fun (ultrafilter_extend_extends (stoneCechUnit : X → StoneCech X)) x
  have heq : u = pure x := h (e1.trans e2.symm)
  have hmem : ({x}ᶜ : Set X) ∈ (u : Filter X) := hu self_mem_nhdsWithin
  rw [heq] at hmem
  exact hmem rfl

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_306911.main := by
  intro X _
  refine ⟨?_, ?_, ⟨fun h => ZetaAux.part_inj_discrete X h, fun h => ?_⟩⟩
  · intro u v h
    refine Ultrafilter.ext fun s => ?_
    have := congrFun h s
    unfold OMA.S_mo_306911.probability at this
    by_cases hu : s ∈ u <;> by_cases hv : s ∈ v <;> simp_all
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_306911.probability]
    · have hu : Set.univ ∈ u := Filter.univ_mem
      simp [OMA.S_mo_306911.probability, hu]
    · intro s t hst
      have hn : ¬ (s ∈ u ∧ t ∈ u) := by
        rintro ⟨hs, ht⟩
        have h1 : s ∩ t ∈ u := inter_mem hs ht
        rw [Set.disjoint_iff_inter_eq_empty.1 hst] at h1
        exact Ultrafilter.empty_notMem h1
      by_cases hs : s ∈ u <;> by_cases ht : t ∈ u
      · exact absurd ⟨hs, ht⟩ hn
      · simp [OMA.S_mo_306911.probability, hs, ht, Ultrafilter.union_mem_iff]
      · simp [OMA.S_mo_306911.probability, hs, ht, Ultrafilter.union_mem_iff]
      · simp [OMA.S_mo_306911.probability, hs, ht, Ultrafilter.union_mem_iff]
  · have := h
    exact ZetaAux.part_discrete_inj X
