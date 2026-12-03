import OMAStatements.S_mo_124540

open LinearMap OMA.S_mo_124540 in
theorem OMA.solution : type_of% @OMA.S_mo_124540.main := by
  classical
  intro K P E _ _ _ _ V _ _ s t f W _ _
  constructor
  · intro a
    constructor
    · intro h
      have hmem : ∀ w, (LinearMap.pi a) w ∈ (constraints s t f).ker := by
        intro w
        rw [LinearMap.mem_ker]
        funext e
        have := congrArg (fun g => g w) (h e)
        simp only [LinearMap.comp_apply] at this
        simp [constraints, this]
      refine ⟨LinearMap.codRestrict _ (LinearMap.pi a) hmem, ?_, ?_⟩
      · intro v
        ext w
        rfl
      · intro u' hu'
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        funext v
        exact congrArg (fun g => g w) (hu' v)
    · rintro ⟨u, hu, -⟩ e
      ext w
      have hmem := (u w).2
      rw [LinearMap.mem_ker] at hmem
      have h1 := congrFun hmem e
      have hs := congrArg (fun g => g w) (hu (s e))
      have ht := congrArg (fun g => g w) (hu (t e))
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply] at hs ht
      simp only [constraints, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Pi.sub_apply, Pi.zero_apply] at h1
      simp only [LinearMap.comp_apply]
      rw [← hs, ← ht]
      exact sub_eq_zero.1 h1
  · intro b
    constructor
    · intro h
      let φ : (∀ v, V v) →ₗ[K] W := LinearMap.lsum K V K b
      have hφ : ∀ v, φ ∘ₗ LinearMap.single K V v = b v := by
        intro v
        ext x
        simp only [φ, LinearMap.comp_apply, LinearMap.lsum_apply, LinearMap.single_apply,
          LinearMap.sum_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hw
          rw [Pi.single_eq_of_ne hw, map_zero]
        · intro hv
          exact absurd (Finset.mem_univ v) hv
      have hle : (relations s t f).range ≤ φ.ker := by
        rintro _ ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        simp only [relations, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.proj_apply, map_sum, map_sub]
        refine Finset.sum_eq_zero fun e _ => ?_
        have h1 := congrArg (fun g => g (y e)) (hφ (s e))
        have h2 := congrArg (fun g => g (f e (y e))) (hφ (t e))
        have h3 := congrArg (fun g => g (y e)) (h e)
        simp only [LinearMap.comp_apply] at h1 h2 h3
        rw [h1, h2, h3, sub_self]
      refine ⟨(relations s t f).range.liftQ φ hle, ?_, ?_⟩
      · intro v
        ext x
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
        exact congrArg (fun g => g x) (hφ v)
      · intro u' hu'
        apply Submodule.linearMap_qext
        apply LinearMap.pi_ext'
        intro v
        ext x
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
        have := congrArg (fun g => g x) (hu' v)
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at this
        rw [this]
        exact (congrArg (fun g => g x) (hφ v)).symm
    · rintro ⟨u, hu, -⟩ e
      ext y
      have hs := congrArg (fun g => g y) (hu (s e))
      have ht := congrArg (fun g => g (f e y)) (hu (t e))
      simp only [LinearMap.comp_apply] at hs ht ⊢
      rw [← hs, ← ht]
      have : Submodule.Quotient.mk (p := (relations s t f).range)
          (LinearMap.single K V (s e) y - LinearMap.single K V (t e) (f e y)) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨LinearMap.single K (fun e => V (s e)) e y, ?_⟩
        simp only [relations, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.proj_apply]
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne
          simp [Pi.single_eq_of_ne hne]
        · simp
      have h' := congrArg u this
      simp only [Submodule.Quotient.mk_sub, map_sub, map_zero] at h'
      exact (sub_eq_zero.1 h').symm
