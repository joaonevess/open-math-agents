import OMAReductions.R_oeis_a085574_R1

namespace A9F085574

open OMA.S_oeis_a085574

def d10 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else x % 10 :: d10 f (x / 10)

lemma d10_eq : ∀ f x, x < 10 ^ f → Nat.digits 10 x = d10 f x
  | 0, x, hx => by
    have : x = 0 := by simpa using hx
    subst this
    simp [d10]
  | f + 1, x, hx => by
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · simp [d10]
    · have h2 : x / 10 < 10 ^ f := by rw [pow_succ] at hx; omega
      rw [Nat.digits_def' (by norm_num) hpos, d10, if_neg (by omega), d10_eq f (x / 10) h2]

def notPal (m : ℕ) : Bool := (d10 13 m).reverse != d10 13 m

def chk (n : ℕ) : Bool :=
  notPal (n * (n + 1) * (n + 2)) && notPal (n * (n + 1) * (n + 2) + 1)

set_option maxRecDepth 100000 in
theorem all_ok : (List.range' 109 4892).all chk = true := by decide +kernel

lemma notPal_sound (m : ℕ) (hm : m < 10 ^ 13) (h : notPal m = true) : ¬ IsPalindrome m := by
  unfold IsPalindrome
  rw [d10_eq 13 m hm]
  simp only [notPal, bne_iff_ne, ne_eq] at h
  exact h

lemma pal_big : IsPalindrome (10 ^ 12 + 1) := by
  unfold IsPalindrome
  rw [d10_eq 13 _ (by norm_num)]
  decide +kernel

lemma main1 (n : ℕ) (h1 : 108 < n) (h2 : n ≤ 5000) : 1 < a n := by
  have hc : chk n = true := List.all_eq_true.1 all_ok n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [chk, Bool.and_eq_true] at hc
  have hN : n * (n + 1) * (n + 2) ≤ 5000 * 5001 * 5002 :=
    Nat.mul_le_mul (Nat.mul_le_mul h2 (by omega)) (by omega)
  show 1 < sInf {k : ℕ | IsPalindrome (n * (n + 1) * (n + 2) + k)}
  generalize n * (n + 1) * (n + 2) = N at hc hN ⊢
  have hb : N + 1 < 10 ^ 12 + 1 := lt_of_le_of_lt (Nat.add_le_add_right hN 1) (by norm_num)
  have hn0 := notPal_sound N (lt_trans (by omega) (show 10 ^ 12 + 1 < 10 ^ 13 by norm_num)) hc.1
  have hn1 := notPal_sound (N + 1) (lt_trans hb (show 10 ^ 12 + 1 < 10 ^ 13 by norm_num)) hc.2
  have hne : {k : ℕ | IsPalindrome (N + k)}.Nonempty :=
    ⟨10 ^ 12 + 1 - N, by
      show IsPalindrome (N + (10 ^ 12 + 1 - N))
      rw [Nat.add_sub_of_le (by omega)]
      exact pal_big⟩
  have hmem : IsPalindrome (N + sInf {k : ℕ | IsPalindrome (N + k)}) := Nat.sInf_mem hne
  by_contra hle
  push_neg at hle
  rcases (show sInf {k : ℕ | IsPalindrome (N + k)} = 0 ∨ sInf {k : ℕ | IsPalindrome (N + k)} = 1 by
    omega) with h0 | h0
  · rw [h0, Nat.add_zero] at hmem
    exact hn0 hmem
  · rw [h0] at hmem
    exact hn1 hmem

end A9F085574

theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := fun n h1 h2 => A9F085574.main1 n h1 h2
