import OMAStatements.S_mo_292173

namespace ZetaAux

lemma block_trace {F X : Type*} [Field F] [Fintype X] [DecidableEq X] {V : X → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)] [∀ x, FiniteDimensional F (V x)]
    (x y : X) (st : V y →ₗ[F] V x) (hx : y = x) :
    LinearMap.trace F (V x) (st ∘ₗ LinearMap.proj y ∘ₗ LinearMap.single F V x) =
      LinearMap.trace F (V x)
        (st.comp (cast (congrArg (fun y' => V x →ₗ[F] V y') hx.symm)
            (LinearMap.id : V x →ₗ[F] V x))) := by
  subst hx
  rw [LinearMap.proj_comp_single_same]
  simp

lemma block_trace_ne {F X : Type*} [Field F] [Fintype X] [DecidableEq X] {V : X → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)] [∀ x, FiniteDimensional F (V x)]
    (x y : X) (st : V y →ₗ[F] V x) (hx : y ≠ x) :
    LinearMap.trace F (V x) (st ∘ₗ LinearMap.proj y ∘ₗ LinearMap.single F V x) = 0 := by
  rw [LinearMap.proj_comp_single_ne F V y x hx]
  simp

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  intro F G X _ _ _ _ _ V _ _ _ g stalk T hT
  have hdecomp : T = ∑ x : X, LinearMap.single F V x ∘ₗ (stalk x ∘ₗ LinearMap.proj (g⁻¹ • x)) := by
    apply LinearMap.ext
    intro s
    funext x
    rw [hT]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne
      rw [Pi.single_eq_of_ne hne.symm]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.trace_comp_comm']
  by_cases hx : g⁻¹ • x = x
  · rw [dif_pos hx]
    exact ZetaAux.block_trace x (g⁻¹ • x) (stalk x) hx
  · rw [dif_neg hx]
    exact ZetaAux.block_trace_ne x (g⁻¹ • x) (stalk x) hx
