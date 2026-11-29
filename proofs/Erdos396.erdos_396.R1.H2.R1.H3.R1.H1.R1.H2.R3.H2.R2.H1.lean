import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3.H2.R2
-- bad is the union over d in [1, L] and primes p = B + j + 1 of P of the t < T with p^2 | M(t+1) - d.
-- For fixed d and p (coprime to M) these t share one residue mod p^2, so t / p^2 is injective on
-- them: at most T / p^2 + 1. Telescoping gives the sum over p > B of T / p^2 at most T / B.
-- A prime p above sqrt(M T) cannot occur, since 0 < M(t+1) - d < M T.

namespace A7E396

open Finset

lemma div_sq_step (T X : ℕ) (hX : 0 < X) : T / (X + 1) ^ 2 + T / (X + 1) ≤ T / X := by
  rw [Nat.le_div_iff_mul_le hX]
  have h1 := Nat.div_mul_le_self T ((X + 1) ^ 2)
  have h2 := Nat.div_mul_le_self T (X + 1)
  have e1 : T / (X + 1) ^ 2 * (X + 1) ^ 2 * X ≤ T * X := Nat.mul_le_mul_right X h1
  have e2 : T / (X + 1) * (X + 1) * (X * (X + 1)) ≤ T * (X * (X + 1)) :=
    Nat.mul_le_mul_right _ h2
  have key : (T / (X + 1) ^ 2 + T / (X + 1)) * X * (X + 1) ^ 2 ≤ T * (X + 1) ^ 2 := by
    nlinarith
  exact Nat.le_of_mul_le_mul_right key (by positivity)

lemma tele (T B : ℕ) (hB : 0 < B) (K : ℕ) :
    ∑ j ∈ range K, T / (B + j + 1) ^ 2 + T / (B + K) ≤ T / B := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have h := div_sq_step T (B + K) (by omega)
    have e : B + (K + 1) = B + K + 1 := by ring
    rw [e]
    linarith

lemma class_card (M p d T : ℕ) (hcop : Nat.Coprime (p ^ 2) M) (hp : 0 < p) (hdM : d ≤ M) :
    ((range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - d)).card ≤ T / p ^ 2 + 1 := by
  have hp2 : 0 < p ^ 2 := by positivity
  calc _ ≤ (range (T / p ^ 2 + 1)).card := by
        apply card_le_card_of_injOn (fun t => t / p ^ 2)
        · intro t ht
          simp only [mem_coe, mem_filter, mem_range] at ht ⊢
          have := Nat.div_le_div_right (c := p ^ 2) ht.1.le
          omega
        · intro t1 ht1 t2 ht2 heq
          have heq' : t1 / p ^ 2 = t2 / p ^ 2 := heq
          simp only [mem_coe, mem_filter, mem_range] at ht1 ht2
          have hd1 : d ≤ M * (t1 + 1) := le_trans hdM (by nlinarith)
          have hd2 : d ≤ M * (t2 + 1) := le_trans hdM (by nlinarith)
          have m1 : d ≡ M * (t1 + 1) [MOD p ^ 2] := (Nat.modEq_iff_dvd' hd1).mpr ht1.2
          have m2 : d ≡ M * (t2 + 1) [MOD p ^ 2] := (Nat.modEq_iff_dvd' hd2).mpr ht2.2
          have m3 : M * (t1 + 1) ≡ M * (t2 + 1) [MOD p ^ 2] := m1.symm.trans m2
          have m4 : t1 + 1 ≡ t2 + 1 [MOD p ^ 2] := Nat.ModEq.cancel_left_of_coprime hcop m3
          have m5 : t1 % p ^ 2 = t2 % p ^ 2 := Nat.ModEq.add_right_cancel' 1 m4
          calc t1 = p ^ 2 * (t1 / p ^ 2) + t1 % p ^ 2 := (Nat.div_add_mod _ _).symm
            _ = p ^ 2 * (t2 / p ^ 2) + t2 % p ^ 2 := by rw [heq', m5]
            _ = t2 := Nat.div_add_mod _ _
    _ = T / p ^ 2 + 1 := card_range _

end A7E396

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2.H1 := by
  intro L B M T hLM hB hM
  try dsimp only
  refine ⟨(Icc 1 L).biUnion (fun d =>
    ((range (Nat.sqrt (M * T) - B)).filter (fun j => (B + j + 1).Prime)).biUnion
      (fun j => (range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d))), ?_, ?_⟩
  · set P := (range (Nat.sqrt (M * T) - B)).filter (fun j => (B + j + 1).Prime) with hP
    calc _ ≤ ∑ d ∈ Icc 1 L, (P.biUnion
          (fun j => (range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d))).card :=
          card_biUnion_le
      _ ≤ ∑ d ∈ Icc 1 L, ∑ j ∈ P, (T / (B + j + 1) ^ 2 + 1) := by
          apply sum_le_sum
          intro d hd
          apply card_biUnion_le.trans
          apply sum_le_sum
          intro j hj
          have hpj : (B + j + 1).Prime := (mem_filter.mp hj).2
          have hdL : d ≤ L := (mem_Icc.mp hd).2
          apply A7E396.class_card
          · exact Nat.Coprime.pow_left 2
              ((Nat.Prime.coprime_iff_not_dvd hpj).mpr (hM _ hpj (by omega)))
          · omega
          · omega
      _ = L * (∑ j ∈ P, T / (B + j + 1) ^ 2 + P.card) := by
          rw [sum_const, Nat.card_Icc, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul,
            mul_one, Nat.add_sub_cancel]
      _ ≤ L * (T / B + P.card) := by
          apply Nat.mul_le_mul_left
          have h1 : ∑ j ∈ P, T / (B + j + 1) ^ 2 ≤
              ∑ j ∈ range (Nat.sqrt (M * T) - B), T / (B + j + 1) ^ 2 :=
            sum_le_sum_of_subset (filter_subset _ _)
          have h2 := A7E396.tele T B hB (Nat.sqrt (M * T) - B)
          exact Nat.add_le_add_right (h1.trans (le_trans (Nat.le_add_right _ _) h2)) _
  · intro t ht d hd hdL p hp hpB hdvd
    simp only [mem_biUnion, mem_filter, mem_range, mem_Icc]
    have hpe : B + (p - B - 1) + 1 = p := by omega
    refine ⟨d, ⟨hd, hdL⟩, p - B - 1, ⟨?_, ?_⟩, ht, ?_⟩
    · have hMt : M ≤ M * (t + 1) := by nlinarith
      have hpos : 0 < M * (t + 1) - d := by omega
      have hle : p ^ 2 ≤ M * (t + 1) - d := Nat.le_of_dvd hpos hdvd
      have hMT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
      have hpp : p * p ≤ M * T :=
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ M * (t + 1) - d := hle
          _ ≤ M * (t + 1) := Nat.sub_le _ _
          _ ≤ M * T := hMT
      have hsq : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr hpp
      omega
    · rw [hpe]
      exact hp
    · rw [hpe]
      exact hdvd
