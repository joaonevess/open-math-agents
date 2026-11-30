import OMAReductions.R_oeis_a307368_R1

namespace A9A307368

def noDivOdd (p : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => (i == 0 || p % (2 * i + 1) != 0) && noDivOdd p i

lemma noDivOdd_spec (p : ℕ) : ∀ k, noDivOdd p k = true → ∀ i, 0 < i → i < k →
    p % (2 * i + 1) ≠ 0 := by
  intro k
  induction k with
  | zero => intro _ i _ h; omega
  | succ k ih =>
    intro h i hi hik
    simp only [noDivOdd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h1 | h1
    · exact ih h.2 i hi h1
    · subst h1
      rcases h.1 with h0 | h0
      · omega
      · exact h0

def isPrimeB (p k : ℕ) : Bool :=
  decide (2 < p) && p % 2 != 0 && decide (p < (2 * k + 1) * (2 * k + 1)) && noDivOdd p k

lemma prime_of_isPrimeB (p k : ℕ) (h : isPrimeB p k = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h2, hodd⟩, hlt⟩, hnd⟩ := h
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega) hn
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd p
  have hm2 := hmp.two_le
  have hmo : p.minFac % 2 = 1 := by
    by_contra hc
    have h2d : 2 ∣ p.minFac := Nat.dvd_of_mod_eq_zero (by omega)
    exact hodd (Nat.mod_eq_zero_of_dvd (h2d.trans hdvd))
  have hi : p.minFac = 2 * (p.minFac / 2) + 1 := by omega
  have hik : p.minFac / 2 < k := by
    by_contra hc
    push Not at hc
    have : 2 * k + 1 ≤ p.minFac := by omega
    have : (2 * k + 1) * (2 * k + 1) ≤ p.minFac ^ 2 := by nlinarith
    omega
  have := noDivOdd_spec p k hnd (p.minFac / 2) (by omega) hik
  rw [← hi] at this
  exact this (Nat.mod_eq_zero_of_dvd hdvd)

def okT (a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, k) :: rest =>
      ((p == 2 || p == 3 || p == 5 || p == 7 || isPrimeB p 5) && isPrimeB (2 * a * p - 1) k) &&
        okT (a + 1) rest

lemma okT_spec : ∀ (l : List (ℕ × ℕ)) (a : ℕ), okT a l = true → ∀ b, a ≤ b → b < a + l.length →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * b * p = q + 1 := by
  intro l
  induction l with
  | nil => intro a _ b h1 h2; simp at h2; omega
  | cons x rest ih =>
    intro a h b h1 h2
    obtain ⟨p, k⟩ := x
    simp only [okT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      have hp : p.Prime := by
        rcases h.1.1 with (((h4 | h4) | h4) | h4) | h4
        · subst h4; exact Nat.prime_two
        · subst h4; exact Nat.prime_three
        · subst h4; exact Nat.prime_five
        · subst h4; norm_num
        · exact prime_of_isPrimeB p 5 h4
      have hq := prime_of_isPrimeB _ k h.1.2
      have hq2 : 2 < 2 * a * p - 1 := by
        simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.2.1.1.1
      exact ⟨p, 2 * a * p - 1, hp, hq, by omega⟩
    · exact ih (a + 1) h.2 b h3 (by simp at h2; omega)

set_option maxRecDepth 100000 in
def T1 : List (ℕ × ℕ) := [(2, 1), (2, 1), (2, 2), (3, 2), (2, 2), (2, 2), (3, 3), (2, 3), (3, 4), (3, 4), (2, 3), (2, 3), (7, 7), (3, 5), (2, 4), (7, 7), (2, 4), (2, 4), (3, 5), (2, 4), (2, 5), (3, 6), (3, 6), (5, 8), (3, 6), (2, 5), (2, 5), (3, 6), (3, 7), (3, 7), (7, 10), (2, 6), (2, 6), (13, 15), (2, 6), (5, 9), (31, 24), (2, 6), (3, 8), (3, 8), (2, 6), (2, 6), (3, 8), (3, 8), (2, 7), (7, 13), (3, 8), (2, 7), (3, 9), (2, 7), (5, 11), (3, 9), (2, 7), (11, 17), (7, 14), (2, 7), (2, 8), (3, 9), (3, 9), (2, 8), (7, 15), (5, 12), (2, 8), (3, 10), (3, 10), (2, 8), (3, 10), (2, 8), (19, 26), (3, 10), (2, 8), (3, 10), (7, 16), (3, 11), (3, 11), (7, 16), (2, 9), (2, 9), (13, 23), (3, 11), (5, 14), (3, 11), (2, 9), (3, 11), (3, 11), (5, 15), (2, 9), (7, 18), (23, 32), (2, 9), (19, 29), (2, 10), (3, 12), (3, 12), (2, 10), (2, 10), (13, 25), (3, 12), (3, 12), (3, 12)]

set_option maxRecDepth 100000 in
def T2 : List (ℕ × ℕ) := [(5, 16), (5, 16), (3, 12), (5, 16), (2, 10), (7, 19), (3, 13), (2, 10), (3, 13), (2, 10), (2, 11), (7, 20), (3, 13), (3, 13), (7, 20), (2, 11), (2, 11), (13, 28), (11, 26), (2, 11), (7, 21), (2, 11), (2, 11), (3, 14), (2, 11), (2, 11), (3, 14), (5, 18), (3, 14), (31, 45), (2, 11), (5, 18), (3, 14), (23, 39), (3, 14), (19, 36), (2, 12), (3, 14), (13, 30), (3, 14), (2, 12), (7, 22), (2, 12), (3, 15), (7, 23), (5, 19), (2, 12), (3, 15), (5, 19), (2, 12), (7, 23), (2, 12), (7, 23), (13, 32), (2, 12), (5, 20), (3, 15), (2, 13), (3, 15), (7, 24), (2, 13), (2, 13), (3, 16), (3, 16), (2, 13), (79, 81), (5, 20), (7, 24), (3, 16), (3, 16), (2, 13), (3, 16), (2, 13), (13, 34), (3, 16), (5, 21), (3, 16), (19, 41), (5, 21), (2, 13), (79, 85), (2, 13), (3, 17), (3, 17), (2, 14), (2, 14), (7, 26), (2, 14), (5, 22), (7, 26), (11, 32), (3, 17), (19, 43), (3, 17), (5, 22), (37, 60), (2, 14), (3, 17), (3, 17), (5, 22)]

set_option maxRecDepth 100000 in
def T3 : List (ℕ × ℕ) := [(11, 33), (37, 61), (2, 14), (3, 17), (3, 18), (2, 14), (2, 14), (13, 37), (5, 23), (2, 14), (7, 27), (11, 34), (3, 18), (3, 18), (2, 15), (2, 15), (3, 18), (3, 18), (11, 35), (3, 18), (2, 15), (2, 15), (7, 28), (5, 24), (13, 38), (7, 28), (2, 15), (2, 15), (3, 19), (2, 15), (5, 24), (37, 66), (29, 58), (5, 24), (3, 19), (29, 58), (2, 15), (3, 19), (3, 19), (3, 19), (7, 29), (2, 16), (2, 16), (13, 40), (17, 46), (2, 16), (3, 19), (2, 16), (3, 19), (3, 19), (11, 37), (3, 19), (7, 30), (3, 20), (2, 16), (7, 30), (11, 38), (2, 16), (3, 20), (2, 16), (5, 26), (3, 20), (2, 16), (3, 20), (7, 30), (2, 16), (3, 20), (3, 20), (3, 20), (3, 20), (7, 31), (2, 16), (2, 17), (31, 65), (5, 26), (2, 17), (7, 31), (3, 20), (5, 26), (7, 31), (2, 17), (5, 27), (3, 21), (11, 40), (3, 21), (7, 32), (3, 21), (2, 17), (3, 21), (11, 40), (2, 17), (13, 44), (2, 17), (5, 27), (7, 32), (29, 66), (2, 17), (3, 21), (11, 41), (5, 27)]
set_option maxRecDepth 100000 in
lemma T1_len : T1.length = 100 := by decide +kernel

set_option maxRecDepth 100000 in
lemma T2_len : T2.length = 100 := by decide +kernel

set_option maxRecDepth 100000 in
lemma T3_len : T3.length = 100 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma T1_ok : okT 1 T1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma T2_ok : okT 101 T2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma T3_ok : okT 201 T3 = true := by decide +kernel

end A9A307368

open A9A307368 in
theorem OMA.solution : OMA.R_oeis_a307368_R1.H1 := by
  intro a ha h0
  rcases Nat.lt_or_ge a 101 with h | h
  · exact okT_spec T1 1 T1_ok a (by omega) (by rw [T1_len]; omega)
  rcases Nat.lt_or_ge a 201 with h' | h'
  · exact okT_spec T2 101 T2_ok a (by omega) (by rw [T2_len]; omega)
  · exact okT_spec T3 201 T3_ok a (by omega) (by rw [T3_len]; omega)
