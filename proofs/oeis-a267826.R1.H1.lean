import OMAReductions.R_oeis_a267826_R1

namespace A8A267826

open OMA.S_oeis_a267826

def sh (m c : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => sh m c K ||| (m <<< (c * K ^ 3))

lemma testBit_sh (m c K i : ℕ) :
    (sh m c K).testBit i = true ↔ ∃ t < K, c * t ^ 3 ≤ i ∧ m.testBit (i - c * t ^ 3) = true := by
  induction K with
  | zero => simp [sh]
  | succ K ih =>
    simp only [sh, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨t, by omega, h1, h2⟩
      · exact ⟨K, by omega, h1, h2⟩
    · rintro ⟨t, ht, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
      · exact Or.inl ⟨t, h, h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩

def M0 : ℕ := sh 1 1 35
def M1 : ℕ := sh M0 2 28
def M2 : ℕ := sh M1 3 24
def M3 : ℕ := sh M2 4 22

lemma bit_iff (n : ℕ) : M3.testBit n = true ↔
    ∃ z < 22, ∃ y < 24, ∃ x < 28, ∃ w < 35, w ^ 3 + 2 * x ^ 3 + 3 * y ^ 3 + 4 * z ^ 3 = n := by
  simp only [M3, M2, M1, M0, testBit_sh, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨z, hz, h1, y, hy, h2, x, hx, h3, w, hw, h4, h5⟩
    exact ⟨z, hz, y, hy, x, hx, w, hw, by omega⟩
  · rintro ⟨z, hz, y, hy, x, hx, w, hw, h⟩
    exact ⟨z, hz, by omega, y, hy, by omega, x, hx, by omega, w, hw, by omega, by omega⟩

lemma lt_of_cube {a b c : ℕ} (h : c * a ^ 3 ≤ 41405) (hb : 41405 < c * b ^ 3) : a < b := by
  by_contra hab
  replace hab := not_lt.mp hab
  have : b ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hab 3
  have : c * b ^ 3 ≤ c * a ^ 3 := Nat.mul_le_mul_left c this
  omega

lemma rep_iff (n : ℕ) (hn : n ≤ 41405) : Rep n ↔ M3.testBit n = true := by
  rw [bit_iff]
  constructor
  · rintro ⟨w, x, y, z, h⟩
    refine ⟨z, ?_, y, ?_, x, ?_, w, ?_, h⟩
    · exact lt_of_cube (c := 4) (by omega) (by norm_num)
    · exact lt_of_cube (c := 3) (by omega) (by norm_num)
    · exact lt_of_cube (c := 2) (by omega) (by norm_num)
    · exact lt_of_cube (c := 1) (by omega) (by norm_num)
  · rintro ⟨z, _, y, _, x, _, w, _, h⟩
    exact ⟨w, x, y, z, h⟩

def L : List ℕ := [18, 22, 39, 60, 63, 74, 76, 77, 100, 103, 106, 107, 117, 126, 178, 180, 201,
  215, 228, 230, 245, 271, 289, 291, 295, 315, 341, 356, 357, 393, 413, 419, 420, 480, 481, 523,
  559, 606, 616, 671, 673, 705, 854, 855, 963, 980, 981, 998, 1103, 1121, 1130, 1298, 1484, 1510,
  1643, 1729, 1849, 1916, 1934, 1946, 1950, 1951, 1975, 1991, 2070, 2168, 2506, 2621, 2799, 2836,
  2848, 2850, 2965, 3092, 3171, 3182, 3323, 3339, 3393, 3414, 3667, 3788, 3846, 3938, 4094, 4184,
  4606, 4981, 4988, 4990, 5310, 5338, 5822, 6130, 6398, 6502, 7419, 7420, 7522, 8119, 9297, 9411,
  10185, 10305, 10580, 11267, 11722, 11871, 13465, 13860, 14844, 15928, 15951, 21015, 21053,
  22149, 22688, 23884, 27093, 29137, 34974, 41405]

def toMask (l : List ℕ) : ℕ := l.foldr (fun e acc => acc ||| (1 <<< e)) 0

lemma testBit_toMask (l : List ℕ) (n : ℕ) : (toMask l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [toMask]
  | cons e l ih =>
    simp only [toMask, List.foldr_cons] at ih ⊢
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, List.mem_cons]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inr h
      · exact Or.inl (by omega)
    · rintro (h | h)
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl h

lemma c1 : (M3 ||| toMask L) &&& (2 ^ 41406 - 1) = 2 ^ 41406 - 1 := by decide +kernel

lemma c2 : M3 &&& toMask L = 0 := by decide +kernel

lemma key (n : ℕ) (hn : n ≤ 41405) : ¬ Rep n ↔ n ∈ L := by
  rw [rep_iff n hn, ← testBit_toMask]
  have e1 := congrArg (fun m => Nat.testBit m n) c1
  have e2 := congrArg (fun m => Nat.testBit m n) c2
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.zero_testBit] at e1 e2
  have hlt : decide (n < 41406) = true := by simp; omega
  rw [hlt] at e1
  cases hM : M3.testBit n <;> cases hE : (toMask L).testBit n <;> simp_all

theorem h1 : OMA.R_oeis_a267826_R1.H1 := by
  have hL : ∀ n ∈ L, n ≤ 41405 := by decide +kernel
  constructor
  · have hs : {n : ℕ | n ≤ 41405 ∧ ¬ Rep n} = ↑L.toFinset := by
      ext n
      simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
      constructor
      · rintro ⟨h1, h2⟩
        exact (key n h1).mp h2
      · intro h
        exact ⟨hL n h, (key n (hL n h)).mpr h⟩
    rw [hs, Set.ncard_coe_finset]
    decide +kernel
  · exact (key 41405 le_rfl).mpr (by decide +kernel)

end A8A267826

theorem OMA.solution : OMA.R_oeis_a267826_R1.H1 := A8A267826.h1
