import OMAStatements.S_mo_222862

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hpos hmono _ t hf hM g
  refine ⟨?_, ?_, ?_⟩
  · exact hf.rpow hM (Or.inl (hpos t).ne')
  · intro fL mL hfL hML
    have hfL_pos : 0 < fL := by
      have h1 : f (t - 1) ≤ fL := by
        apply ge_of_tendsto hfL
        have : Ioo (t - 1) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
        filter_upwards [this] with s hs
        exact hmono hs.1.le
      exact lt_of_lt_of_le (hpos _) h1
    have := hfL.rpow hML (Or.inl hfL_pos.ne')
    exact tendsto_const_nhds.sub this
  · intro df dM hdf hdM
    exact hdf.rpow hdM (hpos t)
