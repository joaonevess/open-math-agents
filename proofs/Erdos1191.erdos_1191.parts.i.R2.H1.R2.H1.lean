import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2

namespace A8E1191

theorem annulus_arith (d n c β L M : ℕ) (hβ : 0 < β) (hM : M = 2 ^ (2 * n) * 2 ^ (2 * n))
    (hβle : β ≤ 2 ^ (2 * n)) (hN : 96 * d * n ≤ 2 ^ (2 * n))
    (h1 : c ^ 2 ≤ β * (c + 2 * L)) (h2 : β * M < 24 * d * n * c ^ 2) :
    M < 96 * d * n * L := by
  have hc : 2 * β ≤ c := by
    by_contra hlt
    push Not at hlt
    have hc2 : c ^ 2 ≤ (2 * β) ^ 2 := Nat.pow_le_pow_left hlt.le 2
    have h3 : β * M < β * (96 * d * n * β) := by
      calc β * M < 24 * d * n * c ^ 2 := h2
        _ ≤ 24 * d * n * (2 * β) ^ 2 := Nat.mul_le_mul_left _ hc2
        _ = β * (96 * d * n * β) := by ring
    have hlt2 : M < 96 * d * n * β := Nat.lt_of_mul_lt_mul_left h3
    have h4 : 96 * d * n * β ≤ M := by rw [hM]; exact Nat.mul_le_mul hN hβle
    omega
  have h5 : 2 * β * c ≤ c * c := Nat.mul_le_mul_right c hc
  have h6 : c ^ 2 ≤ 4 * β * L := by
    have e1 : c ^ 2 = c * c := sq c
    have e2 : β * (c + 2 * L) = β * c + 2 * (β * L) := by ring
    have e3 : 2 * β * c = 2 * (β * c) := by ring
    have e4 : 4 * β * L = 4 * (β * L) := by ring
    rw [e2] at h1
    rw [e3] at h5
    rw [e4]
    omega
  have h7 : β * M < β * (96 * d * n * L) := by
    calc β * M < 24 * d * n * c ^ 2 := h2
      _ ≤ 24 * d * n * (4 * β * L) := Nat.mul_le_mul_left _ h6
      _ = β * (96 * d * n * L) := by ring
  exact Nat.lt_of_mul_lt_mul_left h7

end A8E1191

open Finset in
theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2.H1 := by
  intro d s hd hs
  refine ⟨96 * d + s, by omega, ?_⟩
  intro n hn S _hS hwin W
  classical
  set M := 2 ^ (4 * n) with hMdef
  set T := n / s with hTdef
  have hT1 : 1 ≤ T := (Nat.one_le_div_iff hs).mpr (by omega)
  have h2sT : n ≤ 2 * s * T := by
    have := Nat.lt_div_mul_add (a := n) hs
    have : s ≤ T * s := by nlinarith
    nlinarith
  have hN : 96 * d * n ≤ 2 ^ (2 * n) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 96 * d * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul (by omega) h1.le
    calc 96 * d * n ≤ 2 ^ n * 2 ^ n := h2
      _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
  have hMsq : M = 2 ^ (2 * n) * 2 ^ (2 * n) := by rw [hMdef, ← pow_add]; ring_nf
  let A : ℕ → Finset ℕ := fun t =>
    S.filter (fun x => 2 ^ (5 * n + t * s) < x ∧ x ≤ 2 ^ (5 * n + t * s + s))
  let L : ℕ → Finset (ℕ × ℕ) := fun t =>
    ((A t) ×ˢ (A t)).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + M)
  have hA : ∀ t ∈ range T, ∀ x ∈ A t, x ∈ W := by
    intro t ht x hx
    rw [mem_range] at ht
    have hts : t * s + s ≤ n := by
      have : (t + 1) * s ≤ T * s := Nat.mul_le_mul_right s ht
      have : T * s ≤ n := Nat.div_mul_le_self n s
      nlinarith
    obtain ⟨hxS, hx1, hx2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxS, ?_, ?_⟩
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hx1
    · exact le_trans hx2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsub : (range T).biUnion L ⊆ (W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + M) := by
    intro p hp
    obtain ⟨t, ht, hpt⟩ := mem_biUnion.mp hp
    obtain ⟨hpp, hp2⟩ := mem_filter.mp hpt
    obtain ⟨h1, h2⟩ := mem_product.mp hpp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hA t ht _ h1, hA t ht _ h2⟩, hp2⟩
  have hdisjA : ∀ t t', t < t' → ∀ x ∈ A t, x ∉ A t' := by
    intro t t' htt x hx hx'
    have hle : t * s + s ≤ t' * s := by
      have : (t + 1) * s ≤ t' * s := Nat.mul_le_mul_right s htt
      nlinarith
    have hx2 := (mem_filter.mp hx).2.2
    have hx1 := (mem_filter.mp hx').2.1
    have : 2 ^ (5 * n + t * s + s) ≤ 2 ^ (5 * n + t' * s) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdisj : ((range T : Finset ℕ) : Set ℕ).PairwiseDisjoint L := by
    intro t _ t' _ hne
    show Disjoint (L t) (L t')
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 := (mem_product.mp (mem_filter.mp hp).1).1
    have h1' := (mem_product.mp (mem_filter.mp hp').1).1
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdisjA t t' h _ h1 h1'
    · exact hdisjA t' t h _ h1' h1
  have hcard : ∑ t ∈ range T, (L t).card ≤
      ((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + M)).card := by
    rw [← card_biUnion hdisj]
    exact card_le_card hsub
  have hper : ∀ t ∈ range T, M < 96 * d * n * (L t).card := by
    intro t ht
    rw [mem_range] at ht
    have hts : t * s + s ≤ n := by
      have : (t + 1) * s ≤ T * s := Nat.mul_le_mul_right s ht
      have : T * s ≤ n := Nat.div_mul_le_self n s
      nlinarith
    have hw := hwin (5 * n + t * s) (by omega) (by omega)
    set β := 2 ^ (n + t * s + s) with hβdef
    have hβM : β * M = 2 ^ (5 * n + t * s + s) := by
      rw [hβdef, hMdef, ← pow_add]; ring_nf
    have hβle : β ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hβpos : 0 < β := by positivity
    have h1 := OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2.cell_partition_sq_le (A t)
      (M := β) (h := M) (by positivity)
      (fun x hx => lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hx).2.1)
      (fun x hx => by rw [hβM]; exact (mem_filter.mp hx).2.2)
    have h2 : β * M < 24 * d * n * (A t).card ^ 2 := by
      rw [hβM]
      calc 2 ^ (5 * n + t * s + s) < 4 * d * (A t).card ^ 2 * (5 * n + t * s + s) := hw
        _ ≤ 4 * d * (A t).card ^ 2 * (6 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 24 * d * n * (A t).card ^ 2 := by ring
    exact A8E1191.annulus_arith d n (A t).card β (L t).card M hβpos hMsq hβle hN h1 h2
  have hsum : T * M < 96 * d * n * ∑ t ∈ range T, (L t).card := by
    rw [Finset.mul_sum]
    have := Finset.sum_lt_sum_of_nonempty (s := range T) (f := fun _ => M)
      (g := fun t => 96 * d * n * (L t).card) ⟨0, by rw [mem_range]; omega⟩ hper
    simpa [Finset.sum_const, card_range, smul_eq_mul] using this
  set X := ((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + M)).card with hXdef
  have hfin : T * M < T * (192 * d * s * X) := by
    calc T * M < 96 * d * n * ∑ t ∈ range T, (L t).card := hsum
      _ ≤ 96 * d * n * X := Nat.mul_le_mul_left _ hcard
      _ ≤ 96 * d * (2 * s * T) * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2sT)
      _ = T * (192 * d * s * X) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfin
