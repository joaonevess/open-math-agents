import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1
import Mathlib

/- Variable-change isomorphism of points: copied from the merged proof
   EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H2 (Stoll's EllipticCurves library, Apache-2.0). -/
section A7VC
namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)



lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field


lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field


lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h



namespace Point

variable [W.IsElliptic]


def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]


def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl


def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]


def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

end Point

end WeierstrassCurve.Affine
end A7VC

namespace A7ECR

open WeierstrassCurve EllipticCurveRank
lemma finrank_vc (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : VariableChange ℚ) :
    Module.finrank ℤ (C • W).toAffine.Point = Module.finrank ℤ W.toAffine.Point :=
  (WeierstrassCurve.Affine.Point.equivVariableChange W C).toIntLinearEquiv.finrank_eq

lemma finrank_of_eq {V V' : WeierstrassCurve ℚ} (h : V = V') :
    Module.finrank ℤ V.toAffine.Point = Module.finrank ℤ V'.toAffine.Point := by
  subst h; rfl

lemma exists_reduced (A0 B0 : ℚ) (h : 4 * A0 ^ 3 + 27 * B0 ^ 2 ≠ 0) :
    ∃ v : ℚ, v ≠ 0 ∧ ∃ A B : ℤ, (A : ℚ) = v ^ 4 * A0 ∧ (B : ℚ) = v ^ 6 * B0 ∧
      ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B) := by
  classical
  have hex : ∃ m : ℕ, ∃ v : ℚ, v ≠ 0 ∧ ∃ A B : ℤ, (A : ℚ) = v ^ 4 * A0 ∧ (B : ℚ) = v ^ 6 * B0 ∧
      A.natAbs + B.natAbs = m := by
    refine ⟨_, (A0.den * B0.den : ℚ), by positivity, A0.num * A0.den ^ 3 * B0.den ^ 4,
      B0.num * B0.den ^ 5 * A0.den ^ 6, ?_, ?_, rfl⟩
    · have e := Rat.mul_den_eq_num A0
      push_cast
      linear_combination (-((A0.den : ℚ) ^ 3 * (B0.den : ℚ) ^ 4)) * e
    · have e := Rat.mul_den_eq_num B0
      push_cast
      linear_combination (-((A0.den : ℚ) ^ 6 * (B0.den : ℚ) ^ 5)) * e
  obtain ⟨v, hv, A, B, hA, hB, hm⟩ := Nat.find_spec hex
  refine ⟨v, hv, A, B, hA, hB, ?_⟩
  rintro p hp ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hp2 := hp.two_le
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push_neg at hc
    rw [hc.1, mul_zero] at ha
    rw [hc.2, mul_zero] at hb
    rw [ha, Int.cast_zero] at hA
    rw [hb, Int.cast_zero] at hB
    have h4 : v ^ 4 ≠ 0 := pow_ne_zero 4 hv
    have h6 : v ^ 6 ≠ 0 := pow_ne_zero 6 hv
    have e1 : A0 = 0 := by
      rcases mul_eq_zero.mp hA.symm with h' | h'
      · exact absurd h' h4
      · exact h'
    have e2 : B0 = 0 := by
      rcases mul_eq_zero.mp hB.symm with h' | h'
      · exact absurd h' h6
      · exact h'
    apply h; rw [e1, e2]; ring
  have hsmall : Nat.find hex ≤ a.natAbs + b.natAbs := by
    apply Nat.find_min' hex
    refine ⟨v / p, div_ne_zero hv hpq, a, b, ?_, ?_, rfl⟩
    · have : (A : ℚ) = (p : ℚ) ^ 4 * a := by rw [ha]; push_cast; ring
      rw [div_pow]
      field_simp
      linear_combination hA - this
    · have : (B : ℚ) = (p : ℚ) ^ 6 * b := by rw [hb]; push_cast; ring
      rw [div_pow]
      field_simp
      linear_combination hB - this
  have eA : A.natAbs = p ^ 4 * a.natAbs := by
    rw [ha, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have eB : B.natAbs = p ^ 6 * b.natAbs := by
    rw [hb, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have h4 : 2 ≤ p ^ 4 := le_trans hp2 (Nat.le_self_pow (by norm_num) p)
  have h6 : 2 ≤ p ^ 6 := le_trans hp2 (Nat.le_self_pow (by norm_num) p)
  have m1 := Nat.mul_le_mul_right a.natAbs h4
  have m2 := Nat.mul_le_mul_right b.natAbs h6
  have hpos : 0 < a.natAbs + b.natAbs := by
    rcases hab with h' | h'
    · have := Int.natAbs_pos.mpr h'; omega
    · have := Int.natAbs_pos.mpr h'; omega
  omega

end A7ECR

open WeierstrassCurve EllipticCurveRank in
theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1.H2 := by
  intro E _
  classical
  let C1 : VariableChange ℚ := ⟨1, -E.b₂ / 12, -E.a₁ / 2, -(E.a₃ + (-E.b₂ / 12) * E.a₁) / 2⟩
  have h1 : (C1 • (E : WeierstrassCurve ℚ)).a₁ = 0 := by
    simp only [variableChange_a₁, C1]; simp; ring
  have h2 : (C1 • (E : WeierstrassCurve ℚ)).a₂ = 0 := by
    simp only [variableChange_a₂, C1, b₂]; simp; ring
  have h3 : (C1 • (E : WeierstrassCurve ℚ)).a₃ = 0 := by
    simp only [variableChange_a₃, C1]; simp; ring
  set W1 := C1 • (E : WeierstrassCurve ℚ) with hW1
  have hΔ : W1.Δ ≠ 0 := by
    rw [hW1, variableChange_Δ]
    exact mul_ne_zero (by simp [C1]) (E.isUnit_Δ.ne_zero)
  have hΔ' : 4 * W1.a₄ ^ 3 + 27 * W1.a₆ ^ 2 ≠ 0 := by
    intro hc
    apply hΔ
    simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
    linear_combination (-16) * hc
  obtain ⟨v, hv, A, B, hA, hB, hred⟩ := A7ECR.exists_reduced W1.a₄ W1.a₆ hΔ'
  have hΔZ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hc
    have hc' : (4 * A ^ 3 + 27 * B ^ 2 : ℤ) = (0 : ℚ) := by exact_mod_cast hc
    push_cast at hc'
    rw [hA, hB] at hc'
    apply hΔ'
    have h12 : v ^ 12 ≠ 0 := pow_ne_zero 12 hv
    have : v ^ 12 * (4 * W1.a₄ ^ 3 + 27 * W1.a₆ ^ 2) = 0 := by linear_combination hc'
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h12
    · exact h'
  let E' : RatEllipticCurve := ⟨A, B, hred, hΔZ⟩
  let C2 : VariableChange ℚ := ⟨Units.mk0 v⁻¹ (inv_ne_zero hv), 0, 0, 0⟩
  have hC2 : C2 • W1 = E'.toWeierstrass := by
    ext
    · simp only [variableChange_a₁, C2, h1]; simp [E', RatEllipticCurve.toWeierstrass]
    · simp only [variableChange_a₂, C2, h1, h2]; simp [E', RatEllipticCurve.toWeierstrass]
    · simp only [variableChange_a₃, C2, h1, h3]; simp [E', RatEllipticCurve.toWeierstrass]
    · simp only [variableChange_a₄, C2, h1, h2, h3]
      simp [E', RatEllipticCurve.toWeierstrass, hA]
    · simp only [variableChange_a₆, C2, h1, h2, h3]
      simp [E', RatEllipticCurve.toWeierstrass, hB]
  refine ⟨E', le_of_eq ?_⟩
  show Module.finrank ℤ (E : WeierstrassCurve ℚ).toAffine.Point =
    Module.finrank ℤ E'.toWeierstrass.toAffine.Point
  rw [← A7ECR.finrank_vc (E : WeierstrassCurve ℚ) C1, ← hW1, ← A7ECR.finrank_vc W1 C2, A7ECR.finrank_of_eq hC2]

