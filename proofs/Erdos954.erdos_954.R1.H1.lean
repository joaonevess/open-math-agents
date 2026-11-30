import OMAReductions.R_Erdos954_erdos_954_R1
import Mathlib

namespace A9E954

open Erdos954 Finset Filter Asymptotics

theorem lower (x : ℕ) : x ≤ solutionCount x := by
  have st (k i : ℕ) (h : i ≤ k + 1) : rosenAux k i = rosen i := by
    induction k generalizing i with
    | zero => interval_cases i <;> rfl
    | succ k ih =>
      by_cases e : i = k + 2
      · subst e; simp [rosen, rosenAux]
      · simp [rosenAux, e, ih i (by omega)]
  by_contra! hx
  refine hx.not_ge (le_trans (by simp)
    (card_le_card_of_injOn (fun j => (0, j)) (s := Icc 1 x) ?_ (by simp [Set.InjOn])))
  intro j hj
  simp [rosen_zero] at hj ⊢
  refine ⟨by omega, hj.1, ?_⟩
  rcases j with _ | _ | k
  · omega
  · rw [rosen_one]; omega
  rw [← st (k + 1) (k + 2) (by omega)]
  simp only [rosenAux, if_pos]
  apply Nat.sInf_le
  refine lt_of_le_of_lt (card_le_card fun p hp => ?_) hx
  simp at hp ⊢
  rw [st k _ (by omega), st k _ (by omega)] at hp
  omega

theorem solution :
    (∀ m : ℕ, 1 ≤ m → ∃ C N₀ : ℕ, ∀ x ≥ N₀,
      (Erdos954.solutionCount x - x) ^ (4 * m) ≤ C * x ^ (m + 4)) →
    ∀ ε > (0 : ℝ), (fun x : ℕ ↦ (Erdos954.solutionCount x : ℝ) - x) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ) ^ ((1 : ℝ) / 4 + ε)) := by
  intro hyp ε hε
  set m : ℕ := ⌈1 / ε⌉₊ + 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmε : 1 / ε ≤ (m : ℝ) := by
    rw [hmdef]; push_cast
    linarith [Nat.le_ceil (1 / ε)]
  have h4 : (4 : ℝ) ≤ 4 * m * ε := by
    rw [div_le_iff₀ hε] at hmε
    nlinarith
  obtain ⟨C, N₀, hC⟩ := hyp m hm1
  set K : ℝ := max (C : ℝ) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKC : (C : ℝ) ≤ K := le_max_left _ _
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun x hx => ?_⟩
  have hxN : N₀ ≤ x := le_of_max_le_left hx
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hlow := lower x
  have hbound := hC x hxN
  set D : ℕ := solutionCount x - x with hD
  have hDr : ((solutionCount x : ℝ) - x) = (D : ℝ) := by
    rw [hD, Nat.cast_sub hlow]
  set y : ℝ := (x : ℝ) ^ ((1 : ℝ) / 4 + ε) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by positivity) _
  rw [hDr, Real.norm_natCast, Real.norm_of_nonneg hy0]
  by_contra hlt
  push_neg at hlt
  have hKy0 : 0 ≤ K * y := by positivity
  have h1 : (K * y) ^ (4 * m) < (D : ℝ) ^ (4 * m) :=
    pow_lt_pow_left₀ hlt hKy0 (by omega)
  have h2 : (D : ℝ) ^ (4 * m) ≤ (C : ℝ) * (x : ℝ) ^ (m + 4) := by
    exact_mod_cast hbound
  have hy4 : y ^ (4 * m) = (x : ℝ) ^ (((1 : ℝ) / 4 + ε) * ((4 * m : ℕ) : ℝ)) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hexp : ((m + 4 : ℕ) : ℝ) ≤ ((1 : ℝ) / 4 + ε) * ((4 * m : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hy5 : (x : ℝ) ^ (m + 4) ≤ y ^ (4 * m) := by
    rw [hy4, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1' hexp
  have hK4 : K ≤ K ^ (4 * m) := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ (4 * m) := pow_le_pow_right₀ hK1 (by omega)
  have hxpow0 : 0 ≤ (x : ℝ) ^ (m + 4) := by positivity
  have h3 : (C : ℝ) * (x : ℝ) ^ (m + 4) ≤ (K * y) ^ (4 * m) := by
    rw [mul_pow]
    calc (C : ℝ) * (x : ℝ) ^ (m + 4) ≤ K * (x : ℝ) ^ (m + 4) :=
          mul_le_mul_of_nonneg_right hKC hxpow0
      _ ≤ K ^ (4 * m) * y ^ (4 * m) :=
          mul_le_mul hK4 hy5 hxpow0 (by positivity)
  linarith

end A9E954

theorem OMA.solution : OMA.R_Erdos954_erdos_954_R1.H1 := A9E954.solution
