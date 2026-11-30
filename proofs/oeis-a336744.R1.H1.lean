import OMAReductions.R_oeis_a336744_R1

namespace A9S336744
open OMA.S_oeis_a336744

lemma step (b m : ℕ) (hb : 1 < b) (hm : 0 < m) : Ssq b m = (m % b) ^ 2 + Ssq b (m / b) := by
  unfold Ssq
  rw [Nat.digits_def' hb hm]
  simp

lemma zero (b : ℕ) : Ssq b 0 = 0 := by simp [Ssq]

lemma pos (b m : ℕ) (hb : 1 < b) (hm : 0 < m) : 0 < Ssq b m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [step b m hb hm]
    by_cases h : m % b = 0
    · have hq : 0 < m / b := by
        rcases Nat.eq_zero_or_pos (m / b) with h0 | h0
        · have := Nat.mod_add_div m b
          rw [h0, h] at this
          omega
        · exact h0
      have := ih (m / b) (Nat.div_lt_self hm hb) hq
      omega
    · have : 0 < (m % b) ^ 2 := by positivity
      omega

lemma le4 (m : ℕ) : Ssq 4 m ≤ 3 * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0; simp [zero]
    · rw [step 4 m (by norm_num) hm]
      have h1 := ih (m / 4) (Nat.div_lt_self hm (by norm_num))
      have h2 := Nat.mod_add_div m 4
      have h3 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
        rw [h] at h2 ⊢ <;> norm_num <;> omega

lemma lt4 (m : ℕ) (hm : 28 ≤ m) : Ssq 4 m < m := by
  rw [step 4 m (by norm_num) (by omega)]
  have h1 := le4 (m / 4)
  have h2 := Nat.mod_add_div m 4
  have h3 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
    rw [h] at h2 ⊢ <;> norm_num <;> omega

lemma le2 (m : ℕ) : Ssq 2 m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0; simp [zero]
    · rw [step 2 m (by norm_num) hm]
      have h1 := ih (m / 2) (Nat.div_lt_self hm (by norm_num))
      have h2 := Nat.mod_add_div m 2
      rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h | h <;>
        rw [h] at h2 ⊢ <;> norm_num <;> omega

lemma lt2 (m : ℕ) (hm : 2 ≤ m) : Ssq 2 m < m := by
  rw [step 2 m (by norm_num) (by omega)]
  have h1 := le2 (m / 2)
  have h2 := Nat.mod_add_div m 2
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h | h <;>
    rw [h] at h2 ⊢ <;> norm_num <;> omega

lemma reach (b N T : ℕ) (hb : 1 < b) (hlt : ∀ m, N ≤ m → Ssq b m < m)
    (hfin : ∀ m < N, 1 ≤ m → (Ssq b)^[T] m = 1) :
    ∀ m, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m < N
    · exact ⟨T, hfin m h hm⟩
    · have h1 := hlt m (by omega)
      have h2 := pos b m hb (by omega)
      obtain ⟨t, ht⟩ := ih _ h1 h2
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

lemma fin4 : ∀ m < 28, 1 ≤ m → (Ssq 4)^[6] m = 1 := by decide

end A9S336744

theorem OMA.solution : OMA.R_oeis_a336744_R1.H1 := by
  intro b hb
  rcases hb with rfl | rfl
  · refine ⟨by decide, A9S336744.reach 2 2 0 (by norm_num) A9S336744.lt2 ?_⟩
    intro m hm h1
    have : m = 1 := by omega
    subst this
    rfl
  · exact ⟨by decide, A9S336744.reach 4 28 6 (by norm_num) A9S336744.lt4 A9S336744.fin4⟩
