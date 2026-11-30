import OMAReductions.R_oeis_a246780_R2

namespace A9F246780

open OMA.S_oeis_a246780

lemma pr (k p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) : Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

lemma b_eq (n p v : ℕ) (hn : 0 < n) (hp : Nat.nth Nat.Prime (n - 1) = p) (hp0 : 0 < p)
    (h1 : (p + v) ^ n ≤ p ^ (n + 1)) (h2 : p ^ (n + 1) < (p + v + 1) ^ n) : b n = v := by
  unfold b
  rw [hp]
  have hP : (0 : ℝ) < p := by exact_mod_cast hp0
  have hx0 : (0 : ℝ) ≤ (p : ℝ) ^ (1 + 1 / (n : ℝ)) := Real.rpow_nonneg hP.le _
  have hxn : ((p : ℝ) ^ (1 + 1 / (n : ℝ))) ^ n = (p : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (1 + 1 / (n : ℝ)) * (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [this, Real.rpow_natCast]
  have h1' : ((p : ℝ) + v) ^ n ≤ (p : ℝ) ^ (n + 1) := by exact_mod_cast h1
  have h2' : (p : ℝ) ^ (n + 1) < ((p : ℝ) + v + 1) ^ n := by exact_mod_cast h2
  have hfl : ⌊(p : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊ = p + v := by
    rw [Nat.floor_eq_iff hx0]
    push_cast
    constructor
    · by_contra hc
      push_neg at hc
      have := pow_lt_pow_left₀ hc hx0 hn.ne'
      rw [hxn] at this
      linarith
    · by_contra hc
      push_neg at hc
      have := pow_le_pow_left₀ (by positivity) hc n
      rw [hxn] at this
      linarith
  rw [hfl]
  omega

lemma sInf_eq_of {S : Set ℕ} {t : ℕ} (ht : t ∈ S) (hlt : ∀ m < t, m ∉ S) : sInf S = t :=
  le_antisymm (Nat.sInf_le ht) (le_csInf ⟨t, ht⟩ fun m hm => not_lt.1 fun h => hlt m h hm)

def bt : List ℕ := [0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21]

lemma hb : ∀ n, 1 ≤ n → n ≤ 31 → b n = bt.getD n 0 := by
  intro n h1 h2
  interval_cases n
  · rw [b_eq 1 2 2 (by norm_num) (pr 0 2 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 2 3 2 (by norm_num) (pr 1 3 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 3 5 3 (by norm_num) (pr 2 5 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 4 7 4 (by norm_num) (pr 3 7 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 5 11 6 (by norm_num) (pr 4 11 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 6 13 6 (by norm_num) (pr 5 13 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 7 17 8 (by norm_num) (pr 6 17 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 8 19 8 (by norm_num) (pr 7 19 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 9 23 9 (by norm_num) (pr 8 23 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 10 29 11 (by norm_num) (pr 9 29 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 11 31 11 (by norm_num) (pr 10 31 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 12 37 12 (by norm_num) (pr 11 37 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 13 41 13 (by norm_num) (pr 12 41 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 14 43 13 (by norm_num) (pr 13 43 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 15 47 13 (by norm_num) (pr 14 47 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 16 53 14 (by norm_num) (pr 15 53 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 17 59 15 (by norm_num) (pr 16 59 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 18 61 15 (by norm_num) (pr 17 61 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 19 67 16 (by norm_num) (pr 18 67 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 20 71 16 (by norm_num) (pr 19 71 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 21 73 16 (by norm_num) (pr 20 73 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 22 79 17 (by norm_num) (pr 21 79 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 23 83 17 (by norm_num) (pr 22 83 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 24 89 18 (by norm_num) (pr 23 89 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 25 97 19 (by norm_num) (pr 24 97 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 26 101 19 (by norm_num) (pr 25 101 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 27 103 19 (by norm_num) (pr 26 103 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 28 107 19 (by norm_num) (pr 27 107 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 29 109 19 (by norm_num) (pr 28 109 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 30 113 19 (by norm_num) (pr 29 113 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl
  · rw [b_eq 31 127 21 (by norm_num) (pr 30 127 (by norm_num) (by decide +kernel)) (by norm_num)
      (by norm_num) (by norm_num)]
    rfl


lemma fp (v t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 31) (hv : bt.getD t 0 = v)
    (hlt : ∀ m < t, 1 ≤ m → bt.getD m 0 ≠ v) : firstPos v = t := by
  unfold firstPos
  apply sInf_eq_of
  · exact ⟨h1, by rw [hb t h1 h2, hv]⟩
  · rintro m hm ⟨hm1, hm2⟩
    rw [hb m hm1 (by omega)] at hm2
    exact hlt m hm hm1 hm2

lemma nv (v f t w : ℕ) (hf : firstPos v = f) (ht : f < t) (h2 : t ≤ 31) (hw : bt.getD t 0 = w)
    (hvw : v < w) (hlt : ∀ m < t, f < m → bt.getD m 0 ≤ v) : nextVal v = w := by
  unfold nextVal
  rw [hf]
  have : sInf {m | f < m ∧ v < b m} = t := by
    apply sInf_eq_of
    · refine ⟨ht, ?_⟩
      rw [hb t (by omega) h2, hw]
      exact hvw
    · rintro m hm ⟨hm1, hm2⟩
      rw [hb m (by omega) (by omega)] at hm2
      have := hlt m hm hm1
      omega
  rw [this, hb t (by omega) h2, hw]

lemma a16 : a 16 = 21 := by
  have s0 : seq 0 = 2 := by
    show b 1 = 2
    rw [hb 1 (by norm_num) (by norm_num)]
    rfl
  have s1 : seq 1 = 3 := by
    show nextVal (seq 0) = 3
    rw [s0]
    exact nv 2 1 3 3 (fp 2 1 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s2 : seq 2 = 4 := by
    show nextVal (seq 1) = 4
    rw [s1]
    exact nv 3 3 4 4 (fp 3 3 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s3 : seq 3 = 6 := by
    show nextVal (seq 2) = 6
    rw [s2]
    exact nv 4 4 5 6 (fp 4 4 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s4 : seq 4 = 8 := by
    show nextVal (seq 3) = 8
    rw [s3]
    exact nv 6 5 7 8 (fp 6 5 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s5 : seq 5 = 9 := by
    show nextVal (seq 4) = 9
    rw [s4]
    exact nv 8 7 9 9 (fp 8 7 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s6 : seq 6 = 11 := by
    show nextVal (seq 5) = 11
    rw [s5]
    exact nv 9 9 10 11 (fp 9 9 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s7 : seq 7 = 12 := by
    show nextVal (seq 6) = 12
    rw [s6]
    exact nv 11 10 12 12 (fp 11 10 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s8 : seq 8 = 13 := by
    show nextVal (seq 7) = 13
    rw [s7]
    exact nv 12 12 13 13 (fp 12 12 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s9 : seq 9 = 14 := by
    show nextVal (seq 8) = 14
    rw [s8]
    exact nv 13 13 16 14 (fp 13 13 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s10 : seq 10 = 15 := by
    show nextVal (seq 9) = 15
    rw [s9]
    exact nv 14 16 17 15 (fp 14 16 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s11 : seq 11 = 16 := by
    show nextVal (seq 10) = 16
    rw [s10]
    exact nv 15 17 19 16 (fp 15 17 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s12 : seq 12 = 17 := by
    show nextVal (seq 11) = 17
    rw [s11]
    exact nv 16 19 22 17 (fp 16 19 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s13 : seq 13 = 18 := by
    show nextVal (seq 12) = 18
    rw [s12]
    exact nv 17 22 24 18 (fp 17 22 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s14 : seq 14 = 19 := by
    show nextVal (seq 13) = 19
    rw [s13]
    exact nv 18 24 25 19 (fp 18 24 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have s15 : seq 15 = 21 := by
    show nextVal (seq 14) = 21
    rw [s14]
    exact nv 19 25 31 21 (fp 19 25 (by norm_num) (by norm_num) (by decide) (by decide)) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  exact s15

end A9F246780

theorem OMA.solution : OMA.R_oeis_a246780_R2.H2 := by
  refine ⟨A9F246780.a16, ?_, ?_⟩
  · rw [A9F246780.hb 31 (by norm_num) (by norm_num)]
    rfl
  · intro n h1 h2
    rw [A9F246780.hb n h1 (by omega)]
    have : ∀ m < 31, A9F246780.bt.getD m 0 ≤ 20 := by decide
    exact this n h2
