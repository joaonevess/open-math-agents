import OMAStatements.S_mo_429289

open Polynomial Matrix
theorem ZetaAux.assoc (n : ℕ) (hn : 0 < n) (p q : OMA.S_mo_429289.CycloInt n) (hp : p ≠ 0) :
    let b := AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ)
    let P := Algebra.leftMulMatrix b p
    let Q := Algebra.leftMulMatrix b q
    Associated p q ↔
      (∀ i, P.det ∣ (P.adjugate *ᵥ b.repr q) i) ∧ Q.det.natAbs = P.det.natAbs := by
  intro b P Q
  have hprime : Prime (cyclotomic n ℤ) := (cyclotomic.irreducible hn).prime
  have : IsDomain (OMA.S_mo_429289.CycloInt n) := AdjoinRoot.isDomain_of_prime hprime
  have hdet : ∀ r : OMA.S_mo_429289.CycloInt n, (Algebra.leftMulMatrix b r).det = Algebra.norm ℤ r := by
    intro r; exact (Algebra.norm_eq_matrix_det b r).symm
  have hmulv : ∀ r y : OMA.S_mo_429289.CycloInt n, Algebra.leftMulMatrix b r *ᵥ ⇑(b.repr y) = ⇑(b.repr (r * y)) :=
    fun r y => Algebra.leftMulMatrix_mulVec_repr b r y
  have hPne : P.det ≠ 0 := by
    rw [hdet]
    exact (Algebra.norm_ne_zero_iff_of_basis b).mpr hp
  have hlm_mul : ∀ r s : OMA.S_mo_429289.CycloInt n,
      Algebra.leftMulMatrix b (r * s) = Algebra.leftMulMatrix b r * Algebra.leftMulMatrix b s :=
    fun r s => map_mul _ _ _
  have hlm_one : Algebra.leftMulMatrix b (1 : OMA.S_mo_429289.CycloInt n) = 1 := map_one _
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (Algebra.leftMulMatrix b (u : OMA.S_mo_429289.CycloInt n)).det.natAbs = 1 := by
      have h1 : (Algebra.leftMulMatrix b (u : OMA.S_mo_429289.CycloInt n)).det *
          (Algebra.leftMulMatrix b ((u⁻¹ : (OMA.S_mo_429289.CycloInt n)ˣ) : OMA.S_mo_429289.CycloInt n)).det = 1 := by
        rw [← Matrix.det_mul, ← hlm_mul]
        simp [hlm_one]
      have h2 := congrArg Int.natAbs h1
      rw [Int.natAbs_mul] at h2
      exact Nat.eq_one_of_mul_eq_one_right h2
    refine ⟨?_, ?_⟩
    · intro i
      have : P.adjugate *ᵥ ⇑(b.repr (p * (u : OMA.S_mo_429289.CycloInt n))) = P.det • ⇑(b.repr (u : OMA.S_mo_429289.CycloInt n)) := by
        rw [← hmulv, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
        simp
      rw [this]
      exact ⟨_, rfl⟩
    · show (Algebra.leftMulMatrix b (p * (u : OMA.S_mo_429289.CycloInt n))).det.natAbs = P.det.natAbs
      rw [hlm_mul, Matrix.det_mul, Int.natAbs_mul, hu, mul_one]
  · rintro ⟨hdiv, hnat⟩
    choose w hw using hdiv
    set r : OMA.S_mo_429289.CycloInt n := b.equivFun.symm w with hrdef
    have hr : ⇑(b.repr r) = w := by
      have := b.equivFun.apply_symm_apply w
      rw [← hrdef] at this
      simpa using this
    have hq : q = p * r := by
      have e2 : P.adjugate *ᵥ ⇑(b.repr q) = P.det • w := funext (fun i => by simp [hw i])
      have e1 : P *ᵥ (P.adjugate *ᵥ ⇑(b.repr q)) = P.det • ⇑(b.repr q) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate]
        simp
      rw [e2, Matrix.mulVec_smul, ← hr, hmulv] at e1
      have e3 : ⇑(b.repr (p * r)) = ⇑(b.repr q) := by
        funext i
        have := congrFun e1 i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact mul_left_cancel₀ hPne this
      have e4 : b.repr (p * r) = b.repr q := DFunLike.coe_injective e3
      exact (b.repr.injective e4).symm
    set M := Algebra.leftMulMatrix b r with hM
    have hQ : Q = P * M := by
      show Algebra.leftMulMatrix b q = _
      rw [hq, hlm_mul]
    have hd : M.det.natAbs = 1 := by
      have : P.det.natAbs * M.det.natAbs = P.det.natAbs * 1 := by
        rw [← Int.natAbs_mul, ← Matrix.det_mul, ← hQ, hnat, mul_one]
      exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hPne) this
    have hdd : M.det * M.det = 1 := by
      rcases Int.natAbs_eq_iff.mp hd with h | h <;> simp [h]
    set s : OMA.S_mo_429289.CycloInt n := b.equivFun.symm (M.det • (M.adjugate *ᵥ ⇑(b.repr 1))) with hsdef
    have hs : ⇑(b.repr s) = M.det • (M.adjugate *ᵥ ⇑(b.repr 1)) := by
      have := b.equivFun.apply_symm_apply (M.det • (M.adjugate *ᵥ ⇑(b.repr 1)))
      rw [← hsdef] at this
      simpa using this
    have hrs : r * s = 1 := by
      apply b.repr.injective
      apply DFunLike.coe_injective
      rw [← hmulv, hs, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hdd, one_smul]
    have hru : IsUnit r := ⟨⟨r, s, hrs, by rw [mul_comm]; exact hrs⟩, rfl⟩
    refine ⟨hru.unit, ?_⟩
    rw [IsUnit.unit_spec, hq]

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp
  exact ZetaAux.assoc n hn p q hp
