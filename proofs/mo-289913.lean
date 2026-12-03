import OMAStatements.S_mo_289913

open OMA.S_mo_289913

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K hI hJ hK hIJ T hT hTo
  obtain ⟨_, hJT, hKT⟩ := hT
  obtain ⟨hIO, _, _⟩ := hTo
  have hTbot : T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hJx : J x ∈ Tᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      exact hJT x hx u hu
    have hIJx : I (J x) ∈ T := by
      rw [← Submodule.orthogonal_orthogonal T, Submodule.mem_orthogonal']
      intro u hu
      exact hIO (J x) hJx u hu
    have hKx : K x ∈ Tᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      exact hKT x hx u hu
    have hKxT : K x ∈ T := by rw [← hIJ]; exact hIJx
    have h0 : inner ℝ (K x) (K x) = 0 := by
      rw [Submodule.mem_orthogonal'] at hKx
      exact hKx (K x) hKxT
    have h1 : K x = 0 := inner_self_eq_zero.mp h0
    have h2 := hK x
    rw [h1] at h2
    simpa using h2.symm
  subst hTbot
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hmem : (I x) ∈ (⊤ : Submodule ℝ E) := Submodule.mem_top
  have hxm : x ∈ (⊤ : Submodule ℝ E) := Submodule.mem_top
  have h0 : inner ℝ (I x) (I x) = 0 := by
    have := hIO x (by simp) (I x) (by simp)
    exact this
  have h1 : I x = 0 := inner_self_eq_zero.mp h0
  have h2 := hI x
  rw [h1] at h2
  simpa using h2.symm
