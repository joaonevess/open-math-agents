import OMAStatements.S_mo_435993

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  intro p _hp h a b c
  show let B : Module.Basis (Fin p.natDegree) (ZMod 2) (AdjoinRoot p) := AdjoinRoot.powerBasisAux' h
    let M : Matrix (Fin p.natDegree) (Fin p.natDegree) (ZMod 2) :=
      fun i j => (AdjoinRoot.modByMonicHom h
        (a * AdjoinRoot.root p ^ (2 * (j : ℕ)) + b * AdjoinRoot.root p ^ (j : ℕ))).coeff i
    ∀ x : AdjoinRoot p, a * x ^ 2 + b * x = c ↔ M.mulVec (B.repr x) = B.repr c
  intro B M x
  have h2 : (2 : AdjoinRoot p) = 0 := by
    have : (2 : AdjoinRoot p) = algebraMap (ZMod 2) (AdjoinRoot p) 2 := (map_ofNat _ 2).symm
    rw [this]
    have h0 : (2 : ZMod 2) = 0 := by decide
    rw [h0, map_zero]
  have hc : ∀ c : ZMod 2, c ^ 2 = c := by decide
  let Φ : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    { toFun := fun y => a * y ^ 2 + b * y
      map_add' := fun y z => by
        have e : (y + z) ^ 2 = y ^ 2 + 2 * y * z + z ^ 2 := by ring
        simp only [e, h2]
        ring
      map_smul' := fun r y => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        have := congrArg (algebraMap (ZMod 2) (AdjoinRoot p)) (hc r)
        rw [map_pow] at this
        linear_combination (a * y ^ 2) * this }
  have hΦ : ∀ y, Φ y = a * y ^ 2 + b * y := fun y => rfl
  have hM : ∀ i j, M i j = B.repr (Φ (B j)) i := by
    intro i j
    have hBj : B j = AdjoinRoot.root p ^ (j : ℕ) := (AdjoinRoot.powerBasis' h).basis_eq_pow j
    rw [hΦ, hBj, ← pow_mul, mul_comm (j : ℕ) 2]
    rfl
  have hMe : M = LinearMap.toMatrix B B Φ := by
    ext i j
    rw [hM, LinearMap.toMatrix_apply]
  have key : M.mulVec (B.repr x) = B.repr (Φ x) := by
    rw [hMe, LinearMap.toMatrix_mulVec_repr]
  rw [key]
  constructor
  · intro hh
    have : Φ x = c := hh
    rw [this]
  · intro hh
    exact B.repr.injective (DFunLike.coe_injective hh)
