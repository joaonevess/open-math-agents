import OMAReductions.R_oeis_a261301_R1

namespace A8A261301

open OMA.S_oeis_a261301

def stepF (n v : ℕ) : ℕ := Int.natAbs ((v : ℤ) - (Nat.gcd v n : ℤ))

lemma a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = stepF n (a n) := by
  rw [a, if_neg (by omega)]
  rfl

def chk : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, v, f + 1 =>
    (v != 0 || k == 2 || k == 5 || k == 11 || k == 23 || k == 47 || k == 79 || k == 157 ||
      k == 313 || k == 619 || k == 1237 || k == 2473) && chk (k + 1) (stepF k v) f

lemma chk_sound (f : ℕ) : ∀ k, 1 ≤ k → chk k (a k) f = true → ∀ j, k ≤ j → j < k + f →
    a j = 0 → (j = 2 ∨ j = 5 ∨ j = 11 ∨ j = 23 ∨ j = 47 ∨ j = 79 ∨ j = 157 ∨
      j = 313 ∨ j = 619 ∨ j = 1237 ∨ j = 2473) := by
  induction f with
  | zero => intro k _ _ j h1 h2; omega
  | succ f ih =>
    intro k hk h j hj1 hj2 hz
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_or_lt_of_le hj1 with e | hlt
    · subst e
      omega
    · rw [← a_succ k hk] at h2
      exact ih (k + 1) (by omega) h2 j hlt (by omega) hz

theorem h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → a n = 0 → (n).Prime := by
  have hc : chk 1 1 3000 = true := by decide +kernel
  have ha1 : a 1 = 1 := rfl
  intro n hn1 hn2 hz
  have := chk_sound 3000 1 le_rfl (by rw [ha1]; exact hc) n hn1 (by omega) hz
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end A8A261301

theorem OMA.solution : OMA.R_oeis_a261301_R1.H1 := A8A261301.h1
