import OMAStatements.S_mo_50940

namespace ZetaAux

open OMA.S_mo_50940

theorem branch_Δ (t : ℚˣ) : (branchModel 0 1 2 t).Δ = 64 * (t : ℚ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, branchModel]
  ring

theorem branch_elliptic (t : ℚˣ) : (branchModel 0 1 2 t).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, branch_Δ]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ t.ne_zero))

theorem not_square (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ IsSquare (p * q) := by
  rintro ⟨k, hk⟩
  have h1 : p ∣ k * k := ⟨q, hk.symm⟩
  have h2 : p ∣ k := (Nat.Prime.dvd_mul hp).mp h1 |>.elim id id
  obtain ⟨j, rfl⟩ := h2
  have h3 : p * q = p * (p * (j * j)) := by rw [hk]; ring
  have h4 : q = p * (j * j) := by
    have := Nat.eq_of_mul_eq_mul_left hp.pos h3
    simpa using this
  have h5 : p ∣ q := ⟨j * j, h4⟩
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h5)

noncomputable def tw (p : Nat.Primes) : ℚˣ :=
  Units.mk0 ((p.1 : ℕ) : ℚ) (by exact_mod_cast p.2.ne_zero)

noncomputable def cls (p : Nat.Primes) : CurveClass :=
  curveClass (branchModel 0 1 2 (tw p))

theorem cls_injective : Function.Injective cls := by
  intro p q hpq
  by_contra hne
  have hne' : (p.1 : ℕ) ≠ q.1 := fun h => hne (Subtype.ext h)
  have hq : Quotient.mk _ (branchModel 0 1 2 (tw p)) = Quotient.mk _ (branchModel 0 1 2 (tw q)) :=
    hpq
  obtain ⟨C, hC⟩ := MulAction.orbitRel_apply.mp (Quotient.eq.mp hq)
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [WeierstrassCurve.variableChange_Δ, branch_Δ, branch_Δ] at hΔ
  set r : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hr
  have hpq6 : ((p.1 : ℕ) : ℚ) ^ 6 = (r ^ 2 * ((q.1 : ℕ) : ℚ)) ^ 6 := by
    have h64 : (64 : ℚ) ≠ 0 := by norm_num
    have : 64 * ((p.1 : ℕ) : ℚ) ^ 6 = 64 * (r ^ 2 * ((q.1 : ℕ) : ℚ)) ^ 6 := by
      simp only [tw, Units.val_mk0] at hΔ
      rw [← hΔ]; ring
    exact mul_left_cancel₀ h64 this
  have hp0 : (0 : ℚ) ≤ ((p.1 : ℕ) : ℚ) := by positivity
  have hq0 : (0 : ℚ) ≤ r ^ 2 * ((q.1 : ℕ) : ℚ) := by positivity
  have hpr : ((p.1 : ℕ) : ℚ) = r ^ 2 * ((q.1 : ℕ) : ℚ) :=
    (pow_left_inj₀ hp0 hq0 (by norm_num)).mp hpq6
  have hsq : IsSquare (((p.1 * q.1 : ℕ)) : ℚ) := by
    refine ⟨r * ((q.1 : ℕ) : ℚ), ?_⟩
    rw [Nat.cast_mul]
    calc ((p.1 : ℕ) : ℚ) * ((q.1 : ℕ) : ℚ) = r ^ 2 * ((q.1 : ℕ) : ℚ) * ((q.1 : ℕ) : ℚ) := by
          rw [← hpr]
      _ = r * ((q.1 : ℕ) : ℚ) * (r * ((q.1 : ℕ) : ℚ)) := by ring
  exact not_square p.1 q.1 p.2 q.2 hne' (Rat.isSquare_natCast_iff.mp hsq)

theorem infinite_classes : (fixedBranchClasses 0 1 2).Infinite :=
  Set.infinite_of_injective_forall_mem cls_injective
    (fun p => ⟨tw p, branch_elliptic (tw p), rfl⟩)

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro h
  exact ZetaAux.infinite_classes (h 0 1 2 (by norm_num) (by norm_num) (by norm_num))
