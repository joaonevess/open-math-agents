import OMAReductions.R_oeis_a093245_R1
import Mathlib

namespace A8Quartic
open Polynomial

lemma monic_deg2 (g : ℤ[X]) (hg : g.Monic) (h2 : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  have hc : g.coeff 2 = 1 := by rw [← h2]; exact hg.coeff_natDegree
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow, h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc, map_one, one_mul, pow_zero,
    mul_one, pow_one, zero_add]
  ring

theorem irred (N c : ℤ) (hN : 0 < N) (hc : 0 < c) (hq : ∀ a : ℤ, a ^ 4 + 4 * N * a ^ 2 ≠ 4 * c) :
    Irreducible ((X ^ 2 + C N) ^ 2 + C c : ℤ[X]) := by
  have hdeg : ((X ^ 2 + C N) ^ 2 + C c : ℤ[X]).natDegree = 4 := by compute_degree!
  have hmon : ((X ^ 2 + C N) ^ 2 + C c : ℤ[X]).Monic := by monicity!
  rw [hmon.irreducible_iff_natDegree', hdeg]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg natDegree h
    rw [hdeg] at this
    simp at this
  · intro f g hf hg hfg hmem
    have hsum : f.natDegree + g.natDegree = 4 := by rw [← hdeg, ← hfg, hf.natDegree_mul hg]
    simp only [Finset.mem_Ioc] at hmem
    have hpos : ∀ x : ℤ, 0 < ((X ^ 2 + C N) ^ 2 + C c : ℤ[X]).eval x := by
      intro x
      simp only [eval_add, eval_pow, eval_X, eval_C]
      positivity
    rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with h1 | h2
    · have hgx := hg.eq_X_add_C h1
      have : ((X ^ 2 + C N) ^ 2 + C c : ℤ[X]).eval (-(g.coeff 0)) = 0 := by
        rw [← hfg, eval_mul, hgx]
        simp
      exact (hpos _).ne' this
    · have hf2 : f.natDegree = 2 := by omega
      rw [monic_deg2 f hf hf2, monic_deg2 g hg h2] at hfg
      set a' := f.coeff 1
      set b' := f.coeff 0
      set a := g.coeff 1
      set b := g.coeff 0
      have hL : (X ^ 2 + C a' * X + C b') * (X ^ 2 + C a * X + C b) =
          X ^ 4 + C (a' + a) * X ^ 3 + C (b' + b + a' * a) * X ^ 2 + C (a' * b + b' * a) * X +
            C (b' * b) := by
        simp only [map_add, map_mul]
        ring
      have hR : ((X ^ 2 + C N) ^ 2 + C c : ℤ[X]) =
          X ^ 4 + C 0 * X ^ 3 + C (2 * N) * X ^ 2 + C 0 * X + C (N ^ 2 + c) := by
        simp only [map_add, map_mul, map_pow, map_zero, map_ofNat]
        ring
      rw [hL, hR] at hfg
      have e3 := congrArg (coeff · 3) hfg
      have e2 := congrArg (coeff · 2) hfg
      have e1 := congrArg (coeff · 1) hfg
      have e0 := congrArg (coeff · 0) hfg
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at e3 e2 e1 e0
      norm_num at e3 e2 e1 e0
      clear_value a' b' a b
      have ha' : a' = -a := by linarith
      subst ha'
      have hab : a * (b' - b) = 0 := by linarith
      rcases mul_eq_zero.mp hab with ha | hb
      · subst ha
        nlinarith [sq_nonneg (b - b')]
      · have hbb : b' = b := by linarith
        subst hbb
        apply hq a
        nlinarith
end A8Quartic

open Polynomial in
theorem OMA.solution : OMA.R_oeis_a093245_R1.H2 := by
  intro n hn _ c hc
  have hN : (0 : ℤ) < n := by exact_mod_cast hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine A8Quartic.irred _ _ hN hN ?_
    intro a h
    rcases eq_or_ne a 0 with ha | ha
    · subst ha; linarith
    · have h0 : 0 < a ^ 2 := by positivity
      have h1 : 1 ≤ a ^ 2 := by omega
      nlinarith [sq_nonneg a, pow_two_nonneg (a ^ 2)]
  · push_cast
    refine A8Quartic.irred _ _ hN (by linarith) ?_
    intro a h
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = -1 ∨ 2 ≤ a ∨ a ≤ -2) with ha | ha | ha | ha | ha
    · subst ha; linarith
    · subst ha; linarith
    · subst ha; linarith
    · have : 4 ≤ a ^ 2 := by nlinarith
      nlinarith
    · have : 4 ≤ a ^ 2 := by nlinarith
      nlinarith
