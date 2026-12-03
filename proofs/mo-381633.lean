import OMAStatements.S_mo_381633

namespace ZGD
open MeasureTheory ProbabilityTheory OMA.S_mo_381633

theorem iIndep_of_all {Ω : Type u} {ι : Type v} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ι → MeasurableSpace Ω)
    (h : ∀ i, Indep (m i) (⨆ j ∈ {j | j ≠ i}, m j) μ) : iIndep m μ := by
  classical
  rw [iIndep_iff]
  intro s
  induction s using Finset.induction_on with
  | empty => intro f _; simp
  | insert i s hi ih =>
    intro f hf
    rw [Finset.set_biInter_insert, Finset.prod_insert hi]
    have hmeas : MeasurableSet[⨆ j ∈ {j | j ≠ i}, m j] (⋂ j ∈ s, f j) := by
      refine Finset.measurableSet_biInter s ?_
      intro j hj
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ i}) => m j) j hne) _
        (hf j (Finset.mem_insert_of_mem hj))
    rw [(Indep_iff _ _ _).1 (h i) _ _ (hf i (Finset.mem_insert_self i s)) hmeas,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem indep_of_iIndep {Ω : Type u} {ι : Type v} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ mΩ)
    (h : iIndep m μ) (i : ι) (T : Set ι) (hT : i ∉ T) :
    Indep (m i) (⨆ j ∈ T, m j) μ := by
  have := indep_iSup_of_disjoint hm h (S := {i}) (T := T) (Set.disjoint_singleton_left.2 hT)
  simpa using this

end ZGD

theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  intro Ω ι mΩ μ _ m hm
  refine ⟨?_, ?_⟩
  · intro k G hk h
    exact ⟨hk, fun i => ZGD.indep_of_iIndep μ m hm h i _ (fun hi => hi.1 rfl)⟩
  · constructor
    · rintro ⟨G, hdeg, hind⟩
      refine ZGD.iIndep_of_all μ m fun i => ?_
      have hempty : ∀ j, ¬ G.Adj i j := by
        intro j hj
        have h0 := hdeg i
        have : j ∈ G.neighborSet i := hj
        have h1 : (G.neighborSet i).encard = 0 := by simpa using h0
        rw [Set.encard_eq_zero] at h1
        simp [h1] at this
      have := hind i
      have hset : {j | j ≠ i ∧ ¬ G.Adj i j} = {j | j ≠ i} := by
        ext j; simp [hempty j]
      rw [hset] at this
      exact this
    · intro h
      refine ⟨⊥, ?_, ?_⟩
      · intro i; simp
      · intro i
        exact ZGD.indep_of_iIndep μ m hm h i _ (fun hi => hi.1 rfl)
