import OMAStatements.S_mo_435102

open Polynomial OMA.S_mo_435102 in
theorem OMA.solution : type_of% @OMA.S_mo_435102.main := by
  have hx3 : x ^ 3 = 0 := by
    show (AdjoinRoot.root ((X : ℚ[X]) ^ 3)) ^ 3 = 0
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_self
  have hroot : (x + x ^ 2) ^ 3 = 0 := by
    have : (x + x ^ 2) ^ 3 = x ^ 3 * (1 + x) ^ 3 := by ring
    rw [this, hx3, zero_mul]
  have hsq : (x + x ^ 2) ^ 2 = x ^ 2 := by
    have : (x + x ^ 2) ^ 2 = x ^ 2 + x ^ 3 * (2 + x) := by ring
    rw [this, hx3, zero_mul, add_zero]
  have hxsq : x ^ 2 ≠ 0 := by
    intro h0
    have : AdjoinRoot.mk ((X : ℚ[X]) ^ 3) (X ^ 2) = 0 := by
      rw [map_pow, AdjoinRoot.mk_X]; exact h0
    rw [AdjoinRoot.mk_eq_zero] at this
    have h5 := Polynomial.natDegree_le_of_dvd this (pow_ne_zero 2 Polynomial.X_ne_zero)
    simp at h5
  -- the endomorphism x ↦ x + x^2 and its inverse x ↦ x - x^2
  let f : Jet →ₐ[ℚ] Jet := AdjoinRoot.liftAlgHom ((X : ℚ[X]) ^ 3) (Algebra.ofId ℚ Jet) (x + x ^ 2)
    (by simpa using hroot)
  have hfx : f x = x + x ^ 2 := by
    simp [f, x]
  have hxm : (x - x ^ 2) ^ 3 = 0 := by
    have : (x - x ^ 2) ^ 3 = x ^ 3 * (1 - x) ^ 3 := by ring
    rw [this, hx3, zero_mul]
  let g : Jet →ₐ[ℚ] Jet := AdjoinRoot.liftAlgHom ((X : ℚ[X]) ^ 3) (Algebra.ofId ℚ Jet) (x - x ^ 2)
    (by simpa using hxm)
  have hgx : g x = x - x ^ 2 := by
    simp [g, x]
  have hfg : f.comp g = AlgHom.id ℚ Jet := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    show f (g x) = x
    rw [hgx, map_sub, hfx, map_pow, hfx, hsq]; ring
  have hgf : g.comp f = AlgHom.id ℚ Jet := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    show g (f x) = x
    have hgsq : (x - x ^ 2) ^ 2 = x ^ 2 := by
      have : (x - x ^ 2) ^ 2 = x ^ 2 - x ^ 3 * (2 - x) := by ring
      rw [this, hx3, zero_mul, sub_zero]
    rw [hfx, map_add, hgx, map_pow, hgx, hgsq]; ring
  have hprop : ∀ z : Jet, x ^ 2 * f z = x ^ 2 * z := by
    intro z
    have hgen : Algebra.adjoin ℚ ({x} : Set Jet) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    have hz : z ∈ Algebra.adjoin ℚ ({x} : Set Jet) := by rw [hgen]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [hfx]
      have : x ^ 2 * (x + x ^ 2) = x ^ 3 * (1 + x) := by ring
      rw [this, hx3, zero_mul]
      have : x ^ 2 * x = x ^ 3 := by ring
      rw [this, hx3]
    | algebraMap r =>
      rw [AlgHom.commutes]
    | add y w _ _ ihy ihw =>
      rw [map_add, mul_add, mul_add, ihy, ihw]
    | mul y w _ _ ihy ihw =>
      rw [map_mul]
      calc x ^ 2 * (f y * f w) = (x ^ 2 * f y) * f w := by ring
        _ = (x ^ 2 * y) * f w := by rw [ihy]
        _ = y * (x ^ 2 * f w) := by ring
        _ = y * (x ^ 2 * w) := by rw [ihw]
        _ = x ^ 2 * (y * w) := by ring
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, ?_, hprop, ?_⟩
  · show f x = x + x ^ 2
    exact hfx
  · intro y hy hfy
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
    obtain ⟨w, hw⟩ := hy
    have hy' : y = x + x ^ 2 * w := by rw [← hw]; ring
    have h1 : f y = y + x ^ 2 := by
      have e : (AlgEquiv.ofAlgHom f g hfg hgf) y = f y := rfl
      rw [hy', map_add, map_mul, map_pow, hfx, hsq, hprop w]
      ring
    have h2 : (AlgEquiv.ofAlgHom f g hfg hgf) y = f y := rfl
    rw [h2, h1] at hfy
    apply hxsq
    linear_combination hfy
