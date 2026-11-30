import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1

open NormalNumber Filter

namespace A8Norm

lemma digit_fract (b : ℕ) (x : ℝ) : digitSeq b (Int.fract x) = digitSeq b x := by
  funext n
  simp only [digitSeq, Int.fract_fract]

lemma normal_fract (b : ℕ) (x : ℝ) : IsNormalInBase b (Int.fract x) ↔ IsNormalInBase b x := by
  unfold IsNormalInBase
  rw [digit_fract]

lemma mod_compl {b M m : ℕ} (hb : 0 < b) (hm : m < b * M) :
    (b * M - m - 1) % b = b - 1 - m % b := by
  have hdm := Nat.div_add_mod m b
  have hr := Nat.mod_lt m hb
  have hq : m / b < M := by
    have h1 : b * (m / b) < b * M := by omega
    exact Nat.lt_of_mul_lt_mul_left h1
  obtain ⟨X, hX⟩ : ∃ X, M = X + m / b + 1 := ⟨M - m / b - 1, by omega⟩
  have hM : b * M = b * X + b * (m / b) + b := by rw [hX]; ring
  have he : b * M - m - 1 = (b - 1 - m % b) + b * X := by omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma digit_one_sub {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hy : Irrational y) (n : ℕ) :
    digitSeq b (1 - y) n = b - 1 - digitSeq b y n := by
  unfold digitSeq
  have hf1 : Int.fract (1 - y) = 1 - y := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have hf2 : Int.fract y = y := Int.fract_eq_self.2 ⟨hy0.le, hy1⟩
  rw [hf1, hf2]
  set N : ℕ := b ^ (n + 1) with hN
  have hBN : ((b : ℝ) ^ (n + 1)) = (N : ℝ) := by rw [hN]; push_cast; ring
  rw [hBN]
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by rw [hN]; positivity
    exact_mod_cast this
  set m := ⌊(N : ℝ) * y⌋₊ with hm
  have hle : (m : ℝ) ≤ N * y := Nat.floor_le (by positivity)
  have hlt : (N : ℝ) * y < m + 1 := Nat.lt_floor_add_one _
  have hirr : Irrational ((N : ℝ) * y) := hy.natCast_mul (by positivity)
  have hne : (N : ℝ) * y ≠ m := hirr.ne_nat m
  have hlt2 : (m : ℝ) < N * y := lt_of_le_of_ne hle (Ne.symm hne)
  have hmN : m < N := by
    have : (m : ℝ) < N := by nlinarith
    exact_mod_cast this
  have hfl : ⌊(N : ℝ) * (1 - y)⌋₊ = N - m - 1 := by
    rw [Nat.floor_eq_iff (by nlinarith)]
    have hc : ((N - m - 1 : ℕ) : ℝ) = (N : ℝ) - m - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hc]
    constructor <;> nlinarith
  rw [hfl]
  have hNb : N = b * b ^ n := by rw [hN, pow_succ]; ring
  rw [hNb] at hmN ⊢
  exact mod_compl (by omega) hmN

lemma normal_one_sub {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hy : Irrational y) (h : IsNormalInBase b y) : IsNormalInBase b (1 - y) := by
  intro k w hw
  have hw' : ∀ j, b - 1 - w j < b := fun j => by omega
  have key := h k (fun j => b - 1 - w j) hw'
  have hset : ∀ n : ℕ, ((Finset.range n).filter
      (fun i => ∀ j : Fin k, digitSeq b (1 - y) (i + j) = w j)) =
      ((Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b y (i + j) = b - 1 - w j)) := by
    intro n
    apply Finset.filter_congr
    intro i _
    apply forall_congr'
    intro j
    rw [digit_one_sub hb hy0 hy1 hy]
    have h1 : digitSeq b y (i + j) < b := by
      unfold digitSeq
      exact Nat.mod_lt _ (by omega)
    have h2 := hw j
    omega
  simp only [hset]
  exact key

end A8Norm

open A8Norm in
theorem OMA.solution :
    OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H1 := by
  intro h x hint hirr b hb hnp
  rw [← normal_fract]
  have hy : Irrational (Int.fract x) := by
    rw [Int.fract]
    exact hirr.sub_intCast _
  have hyint : IsIntegral ℤ (Int.fract x) := by
    rw [Int.fract]
    exact hint.sub (isIntegral_intCast _)
  have hy0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hy1 : Int.fract x < 1 := Int.fract_lt_one x
  have hyne : Int.fract x ≠ 0 := by
    intro h0
    exact hy.ne_nat 0 (by simpa using h0)
  have hypos : 0 < Int.fract x := lt_of_le_of_ne hy0 (Ne.symm hyne)
  rcases lt_or_ge (Int.fract x) (1 / 2) with hlt | hge
  · exact h _ hypos hlt hyint hy b hb hnp
  · have hne2 : Int.fract x ≠ 1 / 2 := by
      intro he
      exact hy ⟨1 / 2, by rw [he]; norm_num⟩
    have hgt : 1 / 2 < Int.fract x := lt_of_le_of_ne hge (Ne.symm hne2)
    have hz := h (1 - Int.fract x) (by linarith) (by linarith)
      (isIntegral_one.sub hyint) (by simpa using hy.natCast_sub 1) b hb hnp
    have := normal_one_sub hb (y := 1 - Int.fract x) (by linarith) (by linarith)
      (by simpa using hy.natCast_sub 1) hz
    simpa using this
