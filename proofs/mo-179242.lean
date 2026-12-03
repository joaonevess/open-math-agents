import OMAStatements.S_mo_179242
import Mathlib
namespace ZetaAux179242

noncomputable def hh (s : ℝ) (p : ℕ) : ℝ := -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))

theorem hh_nonneg (s : ℝ) (hs : 1 < s) (p : ℕ) : 0 ≤ hh s p := by
  unfold hh
  have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hx1 : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith)
  have := Real.log_nonpos (by linarith : 0 ≤ 1 - ((p : ℕ) : ℝ) ^ (-s)) (by linarith)
  linarith

theorem hh_pos (s : ℝ) (hs : 1 < s) (p : ℕ) (hp : p.Prime) : 0 < hh s p := by
  unfold hh
  have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hx0 : 0 < ((p : ℕ) : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
  have hx1 : ((p : ℕ) : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp2 (by linarith)
  have := Real.log_neg (by linarith : 0 < 1 - ((p : ℕ) : ℝ) ^ (-s)) (by linarith)
  linarith

theorem hh_le (s : ℝ) (hs : 1 < s) (p : ℕ) : hh s p ≤ 2 * ((p : ℕ) : ℝ) ^ (-s) := by
  unfold hh
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · simp
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hx2 : ((p : ℕ) : ℝ) ^ (-s) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hx3 : ((p : ℕ) : ℝ) ^ (-1 : ℝ) = ((p : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
    have hx4 : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp2
    set x := ((p : ℕ) : ℝ) ^ (-s) with hx
    have hxh : x ≤ 1 / 2 := by linarith
    have h1 : 0 < 1 - x := by linarith
    have h2 : -Real.log (1 - x) = Real.log (1 - x)⁻¹ := by rw [Real.log_inv]
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
    have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ h1]
      nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * x)]
    linarith

theorem hh_summable (s : ℝ) (hs : 1 < s) : Summable (hh s) :=
  Summable.of_nonneg_of_le (hh_nonneg s hs) (hh_le s hs)
    ((Real.summable_nat_rpow.2 (by linarith)).mul_left 2)

theorem key : ∀ s : ℝ, 1 < s →
      let d : Set ℕ → Set ℕ → ℝ := fun P Q =>
        ∑' p : ↥(symmDiff P Q), -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))
      ∀ P Q R : Set ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ Q, p.Prime) → (∀ p ∈ R, p.Prime) →
        d P P = 0 ∧ d P Q = d Q P ∧ (d P Q = 0 → P = Q) ∧ d P R ≤ d P Q + d Q R := by
  intro s hs d P Q R hP hQ hR
  have hsum := hh_summable s hs
  have hd : ∀ P Q : Set ℕ, d P Q = ∑' p : ℕ, (symmDiff P Q).indicator (hh s) p :=
    fun P Q => tsum_subtype (symmDiff P Q) (hh s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd, symmDiff_self]
    simp
  · rw [hd, hd, symmDiff_comm]
  · intro h0
    rw [hd] at h0
    have hsm := (hsum.indicator (symmDiff P Q)).hasSum
    rw [h0] at hsm
    have h1 := (hasSum_zero_iff_of_nonneg
      (fun p => Set.indicator_nonneg (fun p _ => hh_nonneg s hs p) p)).1 hsm
    have h2 : symmDiff P Q = ⊥ := by
      rw [Set.bot_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro p hp
      have h3 := congrFun h1 p
      rw [Set.indicator_of_mem hp] at h3
      have hpr : p.Prime := by
        rcases hp with ⟨hp1, _⟩ | ⟨hp1, _⟩
        · exact hP p hp1
        · exact hQ p hp1
      exact (hh_pos s hs p hpr).ne' h3
    exact symmDiff_eq_bot.1 h2
  · rw [hd, hd, hd, ← Summable.tsum_add (hsum.indicator _) (hsum.indicator _)]
    refine Summable.tsum_le_tsum (fun p => ?_) (hsum.indicator _)
      ((hsum.indicator _).add (hsum.indicator _))
    by_cases hp : p ∈ symmDiff P R
    · rw [Set.indicator_of_mem hp]
      have hsub := symmDiff_triangle P Q R hp
      rcases hsub with h | h
      · rw [Set.indicator_of_mem h]
        have := Set.indicator_nonneg (s := symmDiff Q R) (fun p _ => hh_nonneg s hs p) p
        linarith
      · rw [Set.indicator_of_mem h]
        have := Set.indicator_nonneg (s := symmDiff P Q) (fun p _ => hh_nonneg s hs p) p
        linarith
    · rw [Set.indicator_of_notMem hp]
      exact add_nonneg (Set.indicator_nonneg (fun p _ => hh_nonneg s hs p) p)
        (Set.indicator_nonneg (fun p _ => hh_nonneg s hs p) p)
end ZetaAux179242

theorem OMA.solution : type_of% @OMA.S_mo_179242.main := ZetaAux179242.key
