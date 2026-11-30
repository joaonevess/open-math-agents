import OMAReductions.R_oeis_a038589_R1

namespace A9Slice

open Finset

theorem key (n : ℕ) (x y : ℤ) :
    x ^ 2 + x * y + y ^ 2 ≤ n ↔
      (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ) ≤ x ∧ x ≤ (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ)) ∧
      (⌈(-(x : ℝ) - Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2)) / 2⌉ ≤ y ∧
        y ≤ ⌊(Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2) - (x : ℝ)) / 2⌋) := by
  set r := Real.sqrt (4 * (n : ℝ) / 3) with hr
  set s := Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2) with hs
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hfl : ((⌊r⌋₊ : ℕ) : ℤ) = ⌊r⌋ := Int.natCast_floor_eq_floor hr0
  rw [hfl]
  constructor
  · intro h
    have hR : ((x : ℝ)) ^ 2 + x * y + y ^ 2 ≤ n := by exact_mod_cast h
    have hx2 : (x : ℝ) ^ 2 ≤ 4 * n / 3 := by nlinarith [sq_nonneg (2 * (y : ℝ) + x)]
    have hxabs : |(x : ℝ)| ≤ r := Real.abs_le_sqrt hx2
    have hxle : x ≤ ⌊r⌋ := Int.le_floor.mpr (le_trans (le_abs_self _) hxabs)
    have hxge : -⌊r⌋ ≤ x := by
      have : -x ≤ ⌊r⌋ := Int.le_floor.mpr (by push_cast; exact le_trans (neg_le_abs _) hxabs)
      omega
    have habs : |2 * (y : ℝ) + x| ≤ s := Real.abs_le_sqrt (by nlinarith)
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    exact ⟨⟨hxge, hxle⟩, Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  · rintro ⟨⟨hxge, hxle⟩, hl, hu⟩
    have hxle' : (x : ℝ) ≤ r := le_trans (Int.cast_le.mpr hxle) (Int.floor_le r)
    have hxge' : -(x : ℝ) ≤ r := by
      have : -x ≤ ⌊r⌋ := by omega
      have := le_trans (Int.cast_le (R := ℝ) |>.mpr this) (Int.floor_le r)
      push_cast at this
      exact this
    have hr2 : r ^ 2 = 4 * n / 3 := Real.sq_sqrt (by positivity)
    have hx2 : (x : ℝ) ^ 2 ≤ 4 * n / 3 := by rw [← hr2]; exact sq_le_sq' (by linarith) hxle'
    have hpos : 0 ≤ 4 * (n : ℝ) - 3 * (x : ℝ) ^ 2 := by linarith
    have hs2 : s ^ 2 = 4 * n - 3 * x ^ 2 := Real.sq_sqrt hpos
    have hl' : (-(x : ℝ) - s) / 2 ≤ y := Int.ceil_le.mp hl
    have hu' : (y : ℝ) ≤ (s - x) / 2 := Int.le_floor.mp hu
    have h2 : (2 * (y : ℝ) + x) ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hR : ((x : ℝ)) ^ 2 + x * y + y ^ 2 ≤ n := by nlinarith
    exact_mod_cast hR

theorem slice : OMA.R_oeis_a038589_R1.H1 := by
  classical
  intro n
  set X := (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ) with hX
  set L : ℤ → ℤ := fun x => ⌈(-(x : ℝ) - Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2)) / 2⌉ with hL
  set U : ℤ → ℤ := fun x => ⌊(Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2) - (x : ℝ)) / 2⌋ with hU
  have hS : {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ n} =
      ↑((Icc (-X) X).biUnion (fun x => (Icc (L x) (U x)).image (fun y => (x, y)))) := by
    ext ⟨x, y⟩
    rw [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_biUnion]
    simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    rw [key]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨x, hx, y, hy, rfl, rfl⟩
    · rintro ⟨x', hx', y', hy', rfl, rfl⟩
      exact ⟨hx', hy'⟩
  unfold OMA.S_oeis_a038589.a
  rw [hS, Set.ncard_coe_finset, card_biUnion]
  · push_cast
    apply sum_congr rfl
    intro x _
    rw [card_image_of_injective _ (fun y y' h => by simpa using h), Int.card_Icc]
    congr 2
    ring
  · intro x _ x' _ hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    simp only [mem_image] at hp hp'
    obtain ⟨_, _, rfl⟩ := hp
    obtain ⟨_, _, h⟩ := hp'
    exact hne (congrArg Prod.fst h).symm

end A9Slice

theorem OMA.solution : OMA.R_oeis_a038589_R1.H1 := A9Slice.slice
