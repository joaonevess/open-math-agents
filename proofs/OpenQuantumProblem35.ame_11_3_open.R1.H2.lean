import OMAReductions.R_OpenQuantumProblem35_ame_11_3_open_R1
import Mathlib

namespace A8AME113

open OpenQuantumProblem35

theorem comb_bij {n d m : ℕ} (hm : m ≤ n) :
    Function.Bijective (fun p : Config m d × Config (n - m) d =>
      combineFirst (n := n) (d := d) m hm p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨x, z⟩ ⟨x', z'⟩ h
    simp only at h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congrFun h (leftIndex hm i)
      simpa using this
    · have := congrFun h (rightIndex hm i)
      simpa using this
  · rw [Fintype.card_prod, card_config, card_config, card_config, ← pow_add,
      Nat.add_sub_cancel' hm]

theorem sum_comb {n d m : ℕ} (hm : m ≤ n) (g : Config n d → ℝ) :
    ∑ x : Config m d, ∑ z : Config (n - m) d, g (combineFirst (n := n) (d := d) m hm x z) =
      ∑ w : Config n d, g w := by
  rw [← Fintype.sum_prod_type' (fun x z => g (combineFirst (n := n) (d := d) m hm x z))]
  exact (comb_bij hm).sum_comp g

theorem total {n d : ℕ} (ψ : StateVector n d) (h : IsNormalized ψ) :
    ∑ w : Config n d, ‖ψ w‖ ^ 2 = 1 := by
  have h2 := (isNormalized_iff_norm_sq_eq_one ψ).mp h
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h2
  exact h2

theorem diag_eq {n d m : ℕ} (hm : m ≤ n) (ψ : StateVector n d) (x : Config m d) :
    reducedDensityFirst (n := n) (d := d) m hm ψ x x =
      ((∑ z : Config (n - m) d, ‖ψ (combineFirst (n := n) (d := d) m hm x z)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [reducedDensityFirst]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem bound (n d m : ℕ) (hd : 1 ≤ d) (hm : m ≤ n) (ψ : StateVector n d)
    (hψ : IsNormalized ψ) :
    ((d ^ m : ℝ)⁻¹ ≤
      ∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2) ∧
    ((∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2 ≤ (d ^ m : ℝ)⁻¹) →
      HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ) := by
  set ρ := reducedDensityFirst (n := n) (d := d) m hm ψ with hρ
  set a : Config m d → ℝ := fun x =>
    ∑ z : Config (n - m) d, ‖ψ (combineFirst (n := n) (d := d) m hm x z)‖ ^ 2 with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => by positivity
  have hsum : ∑ x, a x = 1 := by
    rw [ha]
    simp only
    rw [sum_comb hm (fun w => ‖ψ w‖ ^ 2)]
    exact total ψ hψ
  have hdiag : ∀ x, ‖ρ x x‖ ^ 2 = a x ^ 2 := by
    intro x
    rw [hρ, diag_eq hm ψ x, Complex.norm_real, Real.norm_of_nonneg (ha0 x)]
  have hN : (Fintype.card (Config m d) : ℝ) = (d : ℝ) ^ m := by
    rw [card_config]; push_cast; ring
  have hNpos : (0 : ℝ) < (d : ℝ) ^ m := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  set T := ∑ x : Config m d, ∑ y : Config m d, ‖ρ x y‖ ^ 2 with hT
  set D := ∑ x : Config m d, a x ^ 2 with hD
  have hCS : (1 : ℝ) ≤ (d : ℝ) ^ m * D := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Config m d))) (f := a)
    rw [hsum, Finset.card_univ, hN] at this
    simpa using this
  have hrow : ∀ x, a x ^ 2 ≤ ∑ y : Config m d, ‖ρ x y‖ ^ 2 := by
    intro x
    rw [← hdiag x]
    exact Finset.single_le_sum (f := fun y => ‖ρ x y‖ ^ 2) (fun y _ => by positivity)
      (Finset.mem_univ x)
  have hDT : D ≤ T := Finset.sum_le_sum fun x _ => hrow x
  have hlow : ((d : ℝ) ^ m)⁻¹ ≤ D := by
    rw [inv_le_iff_one_le_mul₀ hNpos]
    linarith [hCS, mul_comm ((d : ℝ) ^ m) D]
  refine ⟨le_trans hlow hDT, fun hle => ?_⟩
  -- equality case
  have hDeq : D ≤ ((d : ℝ) ^ m)⁻¹ := le_trans hDT hle
  have hoff : ∀ x y, x ≠ y → ρ x y = 0 := by
    intro x y hxy
    have hrow2 : a x ^ 2 + ‖ρ x y‖ ^ 2 ≤ ∑ y' : Config m d, ‖ρ x y'‖ ^ 2 := by
      rw [← hdiag x]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y' => ‖ρ x y'‖ ^ 2)
        (Finset.subset_univ {x, y}) (fun _ _ _ => by positivity)
      rw [Finset.sum_pair hxy] at this
      exact this
    have hT2 : D + ‖ρ x y‖ ^ 2 ≤ T := by
      have : T - D = ∑ x' : Config m d, (∑ y' : Config m d, ‖ρ x' y'‖ ^ 2 - a x' ^ 2) := by
        rw [hT, hD, ← Finset.sum_sub_distrib]
      have h2 : ∑ y' : Config m d, ‖ρ x y'‖ ^ 2 - a x ^ 2 ≤
          ∑ x' : Config m d, (∑ y' : Config m d, ‖ρ x' y'‖ ^ 2 - a x' ^ 2) :=
        Finset.single_le_sum (f := fun x' => ∑ y' : Config m d, ‖ρ x' y'‖ ^ 2 - a x' ^ 2)
          (fun x' _ => by linarith [hrow x']) (Finset.mem_univ x)
      linarith
    have h0 : ‖ρ x y‖ ^ 2 ≤ 0 := by linarith
    have : ‖ρ x y‖ = 0 := by nlinarith [norm_nonneg (ρ x y)]
    exact norm_eq_zero.mp this
  have hconst : ∀ x, a x = ((d : ℝ) ^ m)⁻¹ := by
    have hvar : ∑ x : Config m d, (a x - ((d : ℝ) ^ m)⁻¹) ^ 2 = D - ((d : ℝ) ^ m)⁻¹ := by
      have e : ∀ x, (a x - ((d : ℝ) ^ m)⁻¹) ^ 2 =
          a x ^ 2 - 2 * ((d : ℝ) ^ m)⁻¹ * a x + ((d : ℝ) ^ m)⁻¹ ^ 2 := fun x => by ring
      simp only [e]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN, hD]
      field_simp
      ring
    have hle0 : ∑ x : Config m d, (a x - ((d : ℝ) ^ m)⁻¹) ^ 2 ≤ 0 := by linarith
    intro x
    have hx := Finset.single_le_sum (f := fun x => (a x - ((d : ℝ) ^ m)⁻¹) ^ 2)
      (fun x _ => by positivity) (Finset.mem_univ x)
    have : (a x - ((d : ℝ) ^ m)⁻¹) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  unfold HasMaximallyMixedFirstReduction
  ext x y
  rw [maximallyMixed_apply]
  split_ifs with hxy
  · subst hxy
    have h1 : ρ x x = ((a x : ℝ) : ℂ) := diag_eq hm ψ x
    have h2 : ((a x : ℝ) : ℂ) = ((Fintype.card (Config m d) : ℂ))⁻¹ := by
      rw [hconst x, card_config]
      simp
    exact h1.trans h2
  · exact hoff x y hxy

end A8AME113

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_11_3_open_R1.H2 :=
  fun n d m hd hm ψ hψ => A8AME113.bound n d m hd hm ψ hψ
