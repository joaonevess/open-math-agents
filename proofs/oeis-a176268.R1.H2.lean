import OMAReductions.R_oeis_a176268_R1
import Mathlib

/-!
# Sparsity of higher prime powers (oeis-a176268.R1.H2)

A prime power `p ^ k ≤ N = C t³` with `k ≥ 2` is either a square `m²` with `2 ≤ m ≤ √N`, or has
`k ≥ 3`, hence `p ≤ (C + 1) t` and `k ≤ log₂ N`. For `t ≥ 4C + 1` the squares number at most
`t² / 2`; with `L = log₂ t ≥ 8C + 16` one has `log₂ N < 4 (L + 1)` and `8 (C + 2) (L + 1) ≤ L (L + 1) ≤ 2^L ≤ t`,
so the other powers also number at most `t² / 2`.
-/

namespace A5A176268

theorem pow_bound (L : ℕ) (hL : 5 ≤ L) : L * (L + 1) ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; nlinarith

theorem solution : ∀ C : ℕ, ∃ T : ℕ, ∀ t ≥ T, ∀ A : Finset ℕ,
    (∀ y ∈ A, y ≤ C*t^3 ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ y = p^k) →
    A.card ≤ t^2 := by
  intro C
  refine ⟨max (4 * C + 1) (2 ^ (8 * C + 16)), ?_⟩
  intro t ht A hA
  have ht1 : 4 * C + 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ^ (8 * C + 16) ≤ t := le_trans (le_max_right _ _) ht
  set N := C * t ^ 3 with hN
  set L := Nat.log 2 t with hL
  have hsub : A ⊆ (Finset.Icc 2 (Nat.sqrt N)).image (fun m => m ^ 2) ∪
      ((Finset.range ((C + 1) * t + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1))).image
        (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro y hy
    obtain ⟨hyN, p, k, hp, hk, rfl⟩ := hA y hy
    rw [Finset.mem_union]
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · left
      rw [Finset.mem_image]
      refine ⟨p ^ j, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · have hj1 : 1 ≤ j := by omega
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
        · rw [Nat.le_sqrt]
          calc p ^ j * p ^ j = p ^ k := by rw [hj, pow_add]
            _ ≤ N := hyN
      · rw [hj, pow_add, sq]
    · right
      rw [Finset.mem_image]
      refine ⟨(p, k), ?_, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      constructor
      · have h3 : 3 ≤ k := by omega
        have hC : C ≤ (C + 1) ^ 3 :=
          le_trans (Nat.le_succ C) (Nat.le_self_pow (by norm_num) _)
        have hp3 : p ^ 3 ≤ ((C + 1) * t) ^ 3 := calc
          p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos h3
          _ ≤ C * t ^ 3 := hyN
          _ ≤ (C + 1) ^ 3 * t ^ 3 := Nat.mul_le_mul_right _ hC
          _ = ((C + 1) * t) ^ 3 := (mul_pow _ _ _).symm
        have := (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).1 hp3
        omega
      · have h2k : 2 ^ k ≤ N := le_trans (Nat.pow_le_pow_left hp.two_le k) hyN
        have := Nat.le_log_of_pow_le (by norm_num) h2k
        omega
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc2 : ((Finset.Icc 2 (Nat.sqrt N)).image (fun m => m ^ 2)).card ≤ Nat.sqrt N :=
    Finset.card_image_le.trans (by simp)
  have hc3 : (((Finset.range ((C + 1) * t + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1))).image
        (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card ≤ ((C + 1) * t + 1) * (Nat.log 2 N + 1) :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have hs : 2 * Nat.sqrt N ≤ t ^ 2 := by
    have h1 : (2 * Nat.sqrt N) ^ 2 ≤ (t ^ 2) ^ 2 := by
      calc (2 * Nat.sqrt N) ^ 2 = 4 * (Nat.sqrt N * Nat.sqrt N) := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_left 4 (Nat.sqrt_le N)
        _ = 4 * C * t ^ 3 := by rw [hN]; ring
        _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (t ^ 2) ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  have hLge : 8 * C + 16 ≤ L := Nat.le_log_of_pow_le (by norm_num) ht2
  have htlt : t < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have hNlt : N < 2 ^ (4 * (L + 1)) := by
    calc N = C * t ^ 3 := rfl
      _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = t ^ 4 := by ring
      _ < (2 ^ (L + 1)) ^ 4 := Nat.pow_lt_pow_left htlt (by norm_num)
      _ = 2 ^ (4 * (L + 1)) := by rw [← pow_mul, mul_comm]
  have hlogN : Nat.log 2 N < 4 * (L + 1) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]; simp
    · exact Nat.log_lt_of_lt_pow (by omega) hNlt
  have hpow : L * (L + 1) ≤ 2 ^ L := pow_bound L (by omega)
  have htL : 2 ^ L ≤ t := Nat.pow_log_le_self 2 (by omega)
  have key : 2 * (((C + 1) * t + 1) * (Nat.log 2 N + 1)) ≤ t ^ 2 := by
    have e1 : (C + 1) * t + 1 ≤ (C + 2) * t := by nlinarith
    have e2 : Nat.log 2 N + 1 ≤ 4 * (L + 1) := by omega
    calc 2 * (((C + 1) * t + 1) * (Nat.log 2 N + 1))
        ≤ 2 * ((C + 2) * t * (4 * (L + 1))) := by gcongr
      _ = t * (8 * (C + 2) * (L + 1)) := by ring
      _ ≤ t * t := by
          apply Nat.mul_le_mul_left
          calc 8 * (C + 2) * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 2 ^ L := hpow
            _ ≤ t := htL
      _ = t ^ 2 := by ring
  linarith

end A5A176268

theorem OMA.solution : OMA.R_oeis_a176268_R1.H2 := A5A176268.solution
