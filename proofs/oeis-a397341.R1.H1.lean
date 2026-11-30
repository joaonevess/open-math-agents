import OMAReductions.R_oeis_a397341_R1

namespace A8A397341

def noDivUp (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => decide (p < d * d) || ((p % d != 0) && noDivUp p f (d + 2))

lemma noDivUp_spec (p : ℕ) : ∀ f d, noDivUp p f d = true → ∀ j, j < f →
    (d + 2 * j) * (d + 2 * j) ≤ p → p % (d + 2 * j) ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ j hj; omega
  | succ f ih =>
    intro d h j hj hsq
    simp only [noDivUp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h
    rcases h with h | h
    · exfalso
      have : d * d ≤ (d + 2 * j) * (d + 2 * j) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · rcases j with _ | j
      · simpa using h.1
      · have e : d + 2 * (j + 1) = d + 2 + 2 * j := by ring
        rw [e] at hsq ⊢
        exact ih (d + 2) h.2 j (by omega) hsq

def isPrimeUp (p : ℕ) : Bool :=
  decide (2 < p) && p % 2 != 0 && decide (p < 400 * 400) && noDivUp p 200 3

lemma prime_of_isPrimeUp (p : ℕ) (h : isPrimeUp p = true) : p.Prime := by
  simp only [isPrimeUp, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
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
  have hj : p.minFac = 3 + 2 * ((p.minFac - 3) / 2) := by omega
  have hsq : p.minFac * p.minFac ≤ p := by nlinarith
  have hlt4 : p.minFac < 400 := by
    by_contra hc
    push Not at hc
    have : 400 * 400 ≤ p.minFac * p.minFac := Nat.mul_le_mul hc hc
    omega
  have := noDivUp_spec p 200 3 hnd ((p.minFac - 3) / 2) (by omega) (by rw [← hj]; exact hsq)
  rw [← hj] at this
  exact this (Nat.mod_eq_zero_of_dvd hdvd)

def len10 (p : ℕ) : ℕ := if p < 10 then 1 else 2

def okT (F : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    (decide (0 < p) && decide (p < 100) && isPrimeUp p && isPrimeUp (F * 10 ^ len10 p + p)) &&
      okT (F + 1) rest

lemma okT_spec : ∀ (l : List ℕ) (F : ℕ), okT F l = true → ∀ G, F ≤ G → G < F + l.length →
    ∃ p, 0 < p ∧ p < 100 ∧ p.Prime ∧ (G * 10 ^ len10 p + p).Prime := by
  intro l
  induction l with
  | nil => intro F _ G h1 h2; simp at h2; omega
  | cons p rest ih =>
    intro F h G h1 h2
    simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      exact ⟨p, h.1.1.1.1, h.1.1.1.2, prime_of_isPrimeUp p h.1.1.2,
        prime_of_isPrimeUp _ h.1.2⟩
    · exact ih (F + 1) h.2 G h3 (by simp at h2; omega)

def tbl : List ℕ := [3, 3, 7, 3, 3, 7, 3, 3, 7, 3, 3, 7, 7, 23, 7, 3, 3, 11, 3, 11, 11, 3, 3, 11, 7, 3, 7, 3, 3, 7, 3, 17, 7, 7, 3, 7, 3, 3, 7, 13, 11, 11, 3, 3, 7, 3, 23, 7, 19, 3, 13, 3, 23, 7, 7, 3, 7, 7, 3, 7, 3, 11, 11, 3, 3, 19, 3, 3, 11, 13, 29, 7, 3, 3, 7, 43, 3, 7, 7, 11, 11, 3, 11, 19, 3, 3, 7, 3, 23, 7, 37, 41, 7, 7, 3, 7, 7, 3, 7, 37]

lemma tbl_len : tbl.length = 100 := by decide

set_option maxHeartbeats 0 in
lemma tbl_ok : okT 1 tbl = true := by decide +kernel

lemma len_eq (p : ℕ) (h0 : 0 < p) (h1 : p < 100) : (Nat.digits 10 p).length = len10 p := by
  unfold len10
  split_ifs with h
  · rw [Nat.digits_def' (by norm_num) h0, show p / 10 = 0 by omega]
    simp
  · rw [Nat.digits_def' (by norm_num) h0, Nat.digits_def' (by norm_num) (show 0 < p / 10 by omega),
      show p / 10 / 10 = 0 by omega]
    simp

end A8A397341

theorem OMA.solution : OMA.R_oeis_a397341_R1.H1 := by
  intro F h1 h2
  obtain ⟨p, hp0, hp1, hp, hc⟩ := A8A397341.okT_spec A8A397341.tbl 1 A8A397341.tbl_ok F h1
    (by rw [A8A397341.tbl_len]; omega)
  refine ⟨p, hp, ?_⟩
  rw [A8A397341.len_eq p hp0 hp1]
  exact hc
