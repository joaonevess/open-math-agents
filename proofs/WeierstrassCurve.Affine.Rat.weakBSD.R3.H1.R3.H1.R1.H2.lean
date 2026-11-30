import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1
import Mathlib

open LSeries in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1.H2 := by
  intro a s hs hb
  set t : ℝ := s.re - 1 / 2 with ht
  have ht1 : 1 < t := by linarith
  have h1 : LSeriesSummable (1 : ℕ → ℂ) (t : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using ht1)
  have hsum : LSeriesSummable (LSeries.convolution (1 : ℕ → ℂ) (1 : ℕ → ℂ)) (t : ℂ) := h1.convolution h1
  rw [LSeriesSummable, ← summable_norm_iff] at hsum ⊢
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  rw [norm_term_eq, norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn'
    rw [convolution_def]
    simp only [Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_re]
    rw [Complex.norm_natCast]
    have hpow : (n : ℝ) ^ s.re = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ t := by
      rw [← Real.rpow_add hnr]; congr 1; rw [ht]; ring
    rw [hpow, div_le_iff₀ (by positivity)]
    calc ‖a n‖ ≤ (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := hb n hn'
      _ = (n.divisorsAntidiagonal.card : ℝ) / (n : ℝ) ^ t *
          ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ t) := by
        field_simp
