import OMAReductions.R_mo_440308_R1

open Filter Set Topology

theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f hfin y hy
  have hy' : {z | f z ≤ f y} ∈ 𝓝 y := hy
  obtain ⟨U, hUsub, hUo, hyU⟩ := mem_nhds_iff.mp hy'
  have hF : IsClosed ({z | IsLocalMax f z} \ {y}) :=
    (hfin.subset Set.diff_subset).isClosed
  have hV : U ∩ ({z | IsLocalMax f z} \ {y})ᶜ ∈ 𝓝 y := by
    apply Filter.inter_mem (hUo.mem_nhds hyU)
    apply hF.isOpen_compl.mem_nhds
    simp
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hV] with z hz hzy
  obtain ⟨hzU, hzF⟩ := hz
  by_contra hlt
  push_neg at hlt
  have hle : f z ≤ f y := hUsub hzU
  have hloc : IsLocalMax f z := by
    have hU : U ∈ 𝓝 z := hUo.mem_nhds hzU
    filter_upwards [hU] with w hw
    have hw' : f w ≤ f y := hUsub hw
    linarith
  exact hzF ⟨hloc, hzy⟩
