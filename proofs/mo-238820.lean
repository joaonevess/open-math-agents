import OMAStatements.S_mo_238820

namespace ZetaAux238820

open OMA.S_mo_238820

abbrev K0 := AlgebraicClosure (ZMod 2)

theorem torsion (x : K0ˣ) : ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
  have hint : IsIntegral (ZMod 2) (x : K0) := Algebra.IsIntegral.isIntegral _
  have : Module.Finite (ZMod 2) (Algebra.adjoin (ZMod 2) {(x : K0)}) :=
    Algebra.finite_adjoin_simple_of_isIntegral hint
  have : Finite (Algebra.adjoin (ZMod 2) {(x : K0)}) := Module.finite_of_finite (ZMod 2)
  let f : ℕ → Algebra.adjoin (ZMod 2) {(x : K0)} := fun n =>
    ⟨(x : K0) ^ n, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) n⟩
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h' : (x : K0) ^ m = (x : K0) ^ n := congrArg Subtype.val h
  have h'' : x ^ m = x ^ n := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h')
  have key : ∀ m n : ℕ, m < n → x ^ m = x ^ n → ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
    intro m n hlt he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine ⟨d + 1, by omega, ?_⟩
    apply mul_left_cancel (a := x ^ m)
    rw [mul_one, ← pow_add]
    rw [show m + (d + 1) = m + d + 1 by ring]
    exact he.symm
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · exact key m n hlt h''
  · exact key n m hlt h''.symm

theorem divisible (x : K0ˣ) (N : ℕ) (hN : 0 < N) : ∃ y : K0ˣ, y ^ N = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K0) hN
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa [Units.val_pow_eq_pow_val] using hz)⟩

theorem tprod_zero (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Additive K0ˣ) :
    PiTensorProduct.tprod ℤ f = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  obtain ⟨N, hN, hNx⟩ := torsion (Additive.toMul (f i0))
  obtain ⟨y, hy⟩ := divisible (Additive.toMul (f i1)) N hN
  have h0 : ((N : ℤ)) • f i0 = 0 := by
    apply Additive.toMul.injective
    simp [toMul_zsmul, hNx]
  have h1 : ((N : ℤ)) • Additive.ofMul y = f i1 := by
    apply Additive.toMul.injective
    simpa [toMul_zsmul] using hy
  have e1 : f = Function.update f i1 ((N : ℤ) • Additive.ofMul y) := by
    rw [h1]; exact (Function.update_eq_self i1 f).symm
  set g := Function.update f i1 (Additive.ofMul y) with hg
  have hg0 : g i0 = f i0 := by
    rw [hg, Function.update_of_ne hne]
  have step1 : PiTensorProduct.tprod ℤ f = (N : ℤ) • PiTensorProduct.tprod ℤ g := by
    conv_lhs => rw [e1]
    exact (PiTensorProduct.tprod ℤ).map_update_smul f i1 (N : ℤ) (Additive.ofMul y)
  have step2 : (N : ℤ) • PiTensorProduct.tprod ℤ g =
      PiTensorProduct.tprod ℤ (Function.update g i0 ((N : ℤ) • g i0)) := by
    have := (PiTensorProduct.tprod ℤ).map_update_smul g i0 (N : ℤ) (g i0)
    rw [this, Function.update_eq_self]
  have step3 : PiTensorProduct.tprod ℤ (Function.update g i0 ((N : ℤ) • g i0)) = 0 := by
    apply MultilinearMap.map_coord_zero _ i0
    simp [hg0, h0]
  rw [step1, step2, step3]

theorem sub (n : ℕ) (hn : 2 ≤ n) : Subsingleton (MilnorK K0 n) := by
  have hall : ∀ x : TensorPower K0 n, x = 0 := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f => rw [tprod_zero n hn f, smul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  refine subsingleton_of_forall_eq 0 ?_
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [hall x]
  rfl

end ZetaAux238820

theorem OMA.solution : type_of% @OMA.S_mo_238820.main :=
  ⟨ZetaAux238820.K0, inferInstance, inferInstance, fun n hn => ZetaAux238820.sub n hn⟩
