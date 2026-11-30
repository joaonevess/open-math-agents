import OMAReductions.R_Erdos455_erdos_455_R1_H1_R1

open Filter Finset

namespace A5Ceil
lemma ceil_inv (ε : ℝ) (hε : 0 < ε) : 0 < ⌈1 / ε⌉₊ ∧ 1 / (⌈1 / ε⌉₊ : ℝ) ≤ ε := by
  have hkpos : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hkR : (0 : ℝ) < ⌈1 / ε⌉₊ := by exact_mod_cast hkpos
  refine ⟨hkpos, ?_⟩
  rw [div_le_iff₀ hkR]
  have := (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
  linarith [mul_comm ε (⌈1 / ε⌉₊ : ℝ)]
end A5Ceil

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H1_R1.H1 := by
  classical
  intro S h ε hε
  obtain ⟨hmpos, hm1⟩ := A5Ceil.ceil_inv (ε / 4) (by positivity)
  set m := ⌈1 / (ε / 4)⌉₊
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h m hmpos)
  have hblk : ∀ k, {v : ℕ | v ∈ Set.Ico (2^k) (2^(k+1)) ∧ v ∈ S}.ncard =
      ((Finset.Ico (2^k) (2^(k+1))).filter (· ∈ S)).card := by
    intro k
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v; simp
  have hind : ∀ i, m * ((Finset.Ico (2^K) (2^(K+i))).filter (· ∈ S)).card ≤ 2^(K+i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : 2^K ≤ 2^(K+i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2^(K+i) ≤ 2^(K+i+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show K + (i+1) = K + i + 1 by ring, ← Finset.Ico_union_Ico_eq_Ico h1 h2,
        Finset.filter_union]
      have hc := Finset.card_union_le ((Finset.Ico (2^K) (2^(K+i))).filter (· ∈ S))
        ((Finset.Ico (2^(K+i)) (2^(K+i+1))).filter (· ∈ S))
      have hb := hK (K+i) (by omega)
      rw [hblk] at hb
      calc m * (((Finset.Ico (2^K) (2^(K+i))).filter (· ∈ S)) ∪
            ((Finset.Ico (2^(K+i)) (2^(K+i+1))).filter (· ∈ S))).card
          ≤ m * (((Finset.Ico (2^K) (2^(K+i))).filter (· ∈ S)).card +
            ((Finset.Ico (2^(K+i)) (2^(K+i+1))).filter (· ∈ S)).card) :=
            Nat.mul_le_mul_left _ hc
        _ = m * ((Finset.Ico (2^K) (2^(K+i))).filter (· ∈ S)).card +
            m * ((Finset.Ico (2^(K+i)) (2^(K+i+1))).filter (· ∈ S)).card := by ring
        _ ≤ 2^(K+i) + 2^(K+i) := add_le_add ih hb
        _ = 2^(K+i+1) := by ring
  filter_upwards [eventually_ge_atTop (2^K), eventually_ge_atTop ⌈2^(K+1)/ε⌉₊] with D hD hD2
  have hD0 : D ≠ 0 := by
    have := Nat.one_le_two_pow (n := K); omega
  set L := Nat.log 2 D
  have hKL : K ≤ L := Nat.le_log_of_pow_le (by norm_num) hD
  have hDlt : D < 2^(L+1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hDle : 2^L ≤ D := Nat.pow_log_le_self 2 hD0
  have hset : {v : ℕ | v ≤ D ∧ v ∈ S}.ncard = ((Finset.range (D+1)).filter (· ∈ S)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  have hsub : (Finset.range (D+1)).filter (· ∈ S) ⊆
      Finset.range (2^K) ∪ (Finset.Ico (2^K) (2^(L+1))).filter (· ∈ S) := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_range] at hv
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    by_cases hvK : v < 2^K
    · left; exact hvK
    · right; exact ⟨⟨by omega, by omega⟩, hv.2⟩
  have hcard : ((Finset.range (D+1)).filter (· ∈ S)).card ≤
      2^K + ((Finset.Ico (2^K) (2^(L+1))).filter (· ∈ S)).card := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range]
  have hT := hind (L+1-K)
  rw [show K + (L+1-K) = L+1 by omega] at hT
  have hmain : m * ((Finset.range (D+1)).filter (· ∈ S)).card ≤ m * 2^K + 2 * D := by
    have h2 : 2^(L+1) ≤ 2 * D := by rw [pow_succ]; omega
    calc m * ((Finset.range (D+1)).filter (· ∈ S)).card
        ≤ m * (2^K + ((Finset.Ico (2^K) (2^(L+1))).filter (· ∈ S)).card) :=
          Nat.mul_le_mul_left _ hcard
      _ = m * 2^K + m * ((Finset.Ico (2^K) (2^(L+1))).filter (· ∈ S)).card := by ring
      _ ≤ m * 2^K + 2 * D := by omega
  rw [hset]
  set c := ((Finset.range (D+1)).filter (· ∈ S)).card
  have hmR : (0:ℝ) < m := by exact_mod_cast hmpos
  have hR : (m:ℝ) * c ≤ m * 2^K + 2 * D := by exact_mod_cast hmain
  have hDR : (2:ℝ)^(K+1)/ε ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast hD2)
  have h2K : (2:ℝ)^K ≤ ε * D / 2 := by
    rw [div_le_iff₀ hε, pow_succ] at hDR; linarith
  have hmε : 4 ≤ (m:ℝ) * ε := by
    rw [div_le_iff₀ hmR] at hm1; linarith
  have hD0R : (0:ℝ) ≤ D := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2K hmR.le
  have h4 := mul_le_mul_of_nonneg_right hmε hD0R
  have : (m:ℝ) * c ≤ m * (ε * D) := by nlinarith
  exact le_of_mul_le_mul_left this hmR
