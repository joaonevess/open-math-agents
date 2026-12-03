import OMAStatements.S_mo_323166

namespace ZetaAux

open OMA.S_mo_323166
open scoped DualNumber DirectSum

theorem der_one {K A : Type} [Field K] [CommRing A] [Algebra K A] (p : A →ₐ[K] K)
    (D : A →ₗ[K] K) (hD : ∀ a b, D (a * b) = p a * D b + D a * p b) : D 1 = 0 := by
  have h := hD 1 1
  simp only [mul_one, one_mul, map_one] at h
  linear_combination (-1 : K) * h

noncomputable def liftEquiv {K A : Type} [Field K] [CommRing A] [Algebra K A] (p : A →ₐ[K] K) :
    LiftAt p ≃ DerivationAt p where
  toFun f := Subtype.mk (p := fun D : A →ₗ[K] K => ∀ a b, D (a * b) = p a * D b + D a * p b)
    { toFun := fun a => TrivSqZeroExt.snd (f.1 a)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    (fun a b => by
      have h1 := f.2 a
      have h2 := f.2 b
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, h1, h2,
        smul_eq_mul, op_smul_eq_mul])
  invFun D :=
    Subtype.mk (p := fun f : A →ₐ[K] DualNumber K => ∀ a, TrivSqZeroExt.fst (f a) = p a)
      { toFun := fun a => TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (D.1 a)
        map_one' := by
          rw [der_one p D.1 D.2]
          ext <;> simp
        map_mul' := fun a b => by
          ext
          · simp
          · simp [TrivSqZeroExt.snd_mul, D.2 a b]
        map_zero' := by ext <;> simp
        map_add' := fun a b => by ext <;> simp
        commutes' := fun c => by
          have h0 : D.1 (algebraMap K A c) = 0 := by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, der_one p D.1 D.2, smul_zero]
          rw [h0]
          ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl] }
      (fun a => by simp)
  left_inv f := by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    show TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (TrivSqZeroExt.snd (f.1 a)) = f.1 a
    rw [← f.2 a]
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq _
  right_inv D := by
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    simp

theorem part2 {K : Type} [Field K] (M : ℤ → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] (d : ∀ i : ℤ, M i →ₗ[K] M (i - 1))
    (hd : ∀ i (x : M i), d (i - 1) (d i x) = 0) :
    ∃! ρ : DualNumber K →ₐ[K] Module.End K (⨁ i, M i),
      ∀ i (x : M i), ρ DualNumber.eps (DirectSum.lof K ℤ M i x) =
        DirectSum.lof K ℤ M (i - 1) (d i x) := by
  classical
  let D : Module.End K (⨁ i, M i) :=
    DirectSum.toModule K ℤ _ (fun i => (DirectSum.lof K ℤ M (i - 1)) ∘ₗ d i)
  have hD : ∀ i (x : M i), D (DirectSum.lof K ℤ M i x) = DirectSum.lof K ℤ M (i - 1) (d i x) :=
    fun i x => by simp [D]
  have hDD : D * D = 0 := by
    apply DirectSum.linearMap_ext
    intro i
    refine LinearMap.ext fun x => ?_
    show D (D (DirectSum.lof K ℤ M i x)) = 0
    rw [hD, hD, hd, map_zero]
  let ρ : DualNumber K →ₐ[K] Module.End K (⨁ i, M i) :=
    DualNumber.lift ⟨(Algebra.ofId K _, D), hDD, fun a => (Algebra.commutes a D).symm⟩
  have hρ : ρ DualNumber.eps = D := by simp [ρ]
  refine ⟨ρ, fun i x => ?_, fun ρ' hρ' => ?_⟩
  · rw [hρ, hD]
  · apply DualNumber.algHom_ext
    rw [hρ]
    apply DirectSum.linearMap_ext
    intro i
    refine LinearMap.ext fun x => ?_
    show ρ' DualNumber.eps (DirectSum.lof K ℤ M i x) = D (DirectSum.lof K ℤ M i x)
    rw [hρ', hD]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_323166.main := by
  refine ⟨fun {K A} _ _ _ p => ⟨ZetaAux.liftEquiv p⟩, ?_⟩
  intro K _ M _ _ d hd
  exact ZetaAux.part2 M d hd
