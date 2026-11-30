import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R1
import Mathlib

open ElliottHalberstamConjecture

namespace A5EH

lemma E_nonneg (x q : ℕ) : 0 ≤ E x q := by
  unfold E
  exact Real.iSup_nonneg (fun _ => abs_nonneg _)

noncomputable def S (θ : ℝ) (x : ℕ) : ℝ := ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q

lemma S_nonneg (θ : ℝ) (x : ℕ) : 0 ≤ S θ x :=
  Finset.sum_nonneg (fun q _ => E_nonneg x q)

lemma S_mono (x : ℕ) (hx : 1 ≤ x) (θ θ' : ℝ) (h : θ ≤ θ') : S θ x ≤ S θ' x := by
  unfold S
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => E_nonneg x q)
  apply Finset.Icc_subset_Icc le_rfl
  apply Nat.floor_le_floor
  apply Real.rpow_le_rpow_of_exponent_le _ h
  exact_mod_cast hx

lemma one_lt_log (x : ℕ) (hx : 2 < x) : 1 < Real.log x := by
  have h3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hpos : (0 : ℝ) < x := by linarith
  rw [Real.lt_log_iff_exp_lt hpos]
  linarith

end A5EH

open A5EH in
theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1.H1 := by
  intro h2 θ hθ A hA
  obtain ⟨X₀, hX⟩ := h2 ⌈1 / (1 - θ)⌉₊ ⌈A⌉₊
  have hterm_nn : ∀ x : ℕ, 0 ≤ S θ x * Real.log x ^ A / x := by
    intro x
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg (S_nonneg θ x)
    exact Real.rpow_nonneg (Real.log_natCast_nonneg x) A
  have hsum_nn : 0 ≤ ∑ y ∈ Finset.range X₀, S θ y * Real.log y ^ A / y :=
    Finset.sum_nonneg (fun y _ => hterm_nn y)
  refine ⟨1 + ∑ y ∈ Finset.range X₀, S θ y * Real.log y ^ A / y, by linarith, ?_⟩
  intro x hx
  change S θ x ≤ _
  have hL := one_lt_log x hx
  have hxpos : (0 : ℝ) < x := by
    have : (3 : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (by linarith) A
  by_cases hxX : X₀ ≤ x
  · have h1 : S θ x ≤ S (1 - 1 / ((⌈1 / (1 - θ)⌉₊ : ℕ) + 2 : ℝ)) x := by
      apply S_mono x (by omega)
      have h1θ : 0 < 1 - θ := by linarith
      have hkge : 1 / (1 - θ) ≤ ((⌈1 / (1 - θ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have hk0 : (0 : ℝ) ≤ ((⌈1 / (1 - θ)⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
      have hlt : 1 / (((⌈1 / (1 - θ)⌉₊ : ℕ) : ℝ) + 2) ≤ 1 - θ := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ h1θ] at hkge
        nlinarith
      linarith
    have h2' := hX x hxX
    have h3 : (x : ℝ) / Real.log x ^ (⌈A⌉₊ : ℕ) ≤ (x : ℝ) / Real.log x ^ A := by
      apply div_le_div_of_nonneg_left hxpos.le hLA
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL.le (Nat.le_ceil A)
    have h4 : (x : ℝ) / Real.log x ^ A ≤
        (1 + ∑ y ∈ Finset.range X₀, S θ y * Real.log y ^ A / y) * x / Real.log x ^ A := by
      rw [mul_div_assoc]
      have : 0 ≤ (x : ℝ) / Real.log x ^ A := by positivity
      nlinarith
    have h2'' : S (1 - 1 / ((⌈1 / (1 - θ)⌉₊ : ℕ) + 2 : ℝ)) x ≤
        (x : ℝ) / Real.log x ^ (⌈A⌉₊ : ℕ) := h2'
    linarith
  · push_neg at hxX
    have hmem : x ∈ Finset.range X₀ := Finset.mem_range.mpr hxX
    have hle : S θ x * Real.log x ^ A / x ≤
        ∑ y ∈ Finset.range X₀, S θ y * Real.log y ^ A / y :=
      Finset.single_le_sum (fun y _ => hterm_nn y) hmem
    have hCx : S θ x * Real.log x ^ A / x ≤
        1 + ∑ y ∈ Finset.range X₀, S θ y * Real.log y ^ A / y := by linarith
    have heq : S θ x = (S θ x * Real.log x ^ A / x) * x / Real.log x ^ A := by
      field_simp
    rw [heq]
    apply div_le_div_of_nonneg_right _ hLA.le
    exact mul_le_mul_of_nonneg_right hCx hxpos.le
