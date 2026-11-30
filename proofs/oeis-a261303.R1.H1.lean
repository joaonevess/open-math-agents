import OMAReductions.R_oeis_a261303_R1

namespace A8A261303

open OMA.S_oeis_a261303

def stepF (n v : ℕ) : ℕ := Int.natAbs ((v : ℤ) - (Nat.gcd v (3 * n + 2) : ℤ))

lemma a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = stepF n (a n) := by
  rw [a, if_neg (by omega)]
  rfl

def chk : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, v, f + 1 =>
    (v != 0 || k == 2 || k == 5 || k == 23 || k == 89 || k == 337 || k == 1335) &&
      chk (k + 1) (stepF k v) f

lemma chk_sound (f : ℕ) : ∀ k, 1 ≤ k → chk k (a k) f = true → ∀ j, k ≤ j → j < k + f →
    a j = 0 → (j = 2 ∨ j = 5 ∨ j = 23 ∨ j = 89 ∨ j = 337 ∨ j = 1335) := by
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

theorem h1 : ∀ n : ℕ, 2 < n → n ≤ 3000 → a n = 0 → (3 * n + 2).Prime := by
  have hc : chk 1 1 3000 = true := by decide +kernel
  have ha1 : a 1 = 1 := rfl
  intro n hn1 hn2 hz
  have := chk_sound 3000 1 le_rfl (by rw [ha1]; exact hc) n (by omega) (by omega) hz
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  all_goals norm_num

end A8A261303

theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 := A8A261303.h1
