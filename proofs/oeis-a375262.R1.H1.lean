import OMAReductions.R_oeis_a375262_R1
import Mathlib

namespace A8A375262

open Finset

lemma term (p : ℝ) (hp : 2 ≤ p) : 1 + 1 / p ≤ (p + 1) / (p - 1) := by
  rw [le_div_iff₀ (by linarith)]
  have h0 : 0 < 1 / p := by positivity
  have h1 : 1 / p * p = 1 := by field_simp
  nlinarith

lemma prod_ge (t a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ht : ∀ k, 1 + a k ≤ t k) (N : ℕ) :
    1 + ∑ k ∈ range N, a k ≤ ∏ k ∈ range N, t k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ k ∈ range N, a k := Finset.sum_nonneg (fun k _ => ha k)
    have h1 := ha N
    have h2 := ht N
    have hP : 0 ≤ ∏ k ∈ range N, t k - (1 + ∑ k ∈ range N, a k) := by linarith
    have ht0 : 0 ≤ t N := by linarith
    nlinarith [mul_nonneg hP ht0, mul_nonneg hS h1,
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 + ∑ k ∈ range N, a k) (by linarith : 0 ≤ t N - (1 + a N))]

lemma not_summ : ¬ Summable (fun k : ℕ => 1 / (Nat.nth Nat.Prime k : ℝ)) := by
  intro h
  apply Nat.Primes.not_summable_one_div
  have hinj : Function.Injective
      (fun k : ℕ => (⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩ : Nat.Primes)) := by
    intro i j hij
    exact Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val hij)
  have hsurj : Function.Surjective
      (fun k : ℕ => (⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩ : Nat.Primes)) := by
    rintro ⟨p, hp⟩
    exact ⟨Nat.count Nat.Prime p, Subtype.ext (Nat.nth_count hp)⟩
  let e : ℕ ≃ Nat.Primes := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  exact (e.summable_iff (f := fun p : Nat.Primes => (1 / p : ℝ))).mp h

theorem h1 : OMA.R_oeis_a375262_R1.H1 := by
  intro R
  have hf : ∀ k, 0 ≤ 1 / (Nat.nth Nat.Prime k : ℝ) := fun k => by positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp not_summ
  obtain ⟨N, hN⟩ := (ht.eventually_ge_atTop (R : ℝ)).exists
  refine ⟨N, ?_⟩
  have key : (R : ℝ) ≤ ((∏ k ∈ range N,
      (((Nat.nth Nat.Prime k : ℚ) + 1) / ((Nat.nth Nat.Prime k : ℚ) - 1)) : ℚ) : ℝ) := by
    push_cast
    have hp := prod_ge (fun k => ((Nat.nth Nat.Prime k : ℝ) + 1) / ((Nat.nth Nat.Prime k : ℝ) - 1))
      (fun k => 1 / (Nat.nth Nat.Prime k : ℝ)) hf
      (fun k => term _ (by exact_mod_cast (Nat.prime_nth_prime k).two_le)) N
    linarith
  exact_mod_cast key

end A8A375262

theorem OMA.solution : OMA.R_oeis_a375262_R1.H1 := A8A375262.h1
