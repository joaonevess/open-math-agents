import OMAReductions.R_oeis_a387890_R1

namespace A8A387890

open OMA.S_oeis_a387890

lemma sq_lt {k m : ℕ} (h : k ^ 2 < m ^ 2) : k < m := by
  by_contra hc
  have := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 2
  omega

lemma pp_char (n : ℕ) (h1 : 85184 < n) (h2 : n < 97344) (hp : PerfectPower n) :
    (∃ m, n = m ^ 2) ∨ n = 91125 ∨ n = 97336 := by
  obtain ⟨b, e, hb, he, rfl⟩ := hp
  rcases Nat.lt_or_ge e 3 with he3 | he3
  · left
    exact ⟨b, by rw [show e = 2 by omega]⟩
  rcases Nat.lt_or_ge e 4 with he4 | he4
  · have he' : e = 3 := by omega
    subst he'
    right
    have hb1 : 44 < b := by
      by_contra hc
      have : b ^ 3 ≤ 44 ^ 3 := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 3
      norm_num at this
      omega
    have hb2 : b < 47 := by
      by_contra hc
      have : 47 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 3
      norm_num at this
      omega
    interval_cases b <;> (revert h1 h2; norm_num)
  · exfalso
    have hb2 : b < 18 := by
      by_contra hc
      have h1' : 18 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 4
      have h2' : b ^ 4 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he4
      norm_num at h1'
      omega
    have he2 : e < 17 := by
      by_contra hc
      have h1' : 2 ^ 17 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hc)
      have h2' : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
      norm_num at h1'
      omega
    interval_cases b <;> interval_cases e <;> (revert h1 h2; norm_num)

lemma gap1 : GapAt 85184 80 := by
  refine ⟨by decide, by decide, by norm_num, ⟨44, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨292, 2, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro n h1 h2 hp
  rcases pp_char n h1 (by omega) hp with ⟨m, rfl⟩ | rfl | rfl
  · have hm1 : 291 < m := sq_lt (by norm_num; omega)
    have hm2 : m < 292 := sq_lt (by norm_num; omega)
    omega
  · omega
  · omega

lemma gap2 : GapAt 97336 8 := by
  refine ⟨by decide, by decide, by norm_num, ⟨46, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨312, 2, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro n h1 h2 hp
  rcases pp_char n (by omega) (by omega) hp with ⟨m, rfl⟩ | rfl | rfl
  · have hm1 : 311 < m := sq_lt (by norm_num; omega)
    have hm2 : m < 312 := sq_lt (by norm_num; omega)
    omega
  · omega
  · omega

lemma no_mid : ∀ n : ℕ, 85184 < n → n < 97336 → ∀ g, ¬ GapAt n g := by
  intro n h1 h2 g hg
  obtain ⟨hev, hev2, _, hpn, hpn2, hbet⟩ := hg
  rcases pp_char n h1 (by omega) hpn with ⟨m, rfl⟩ | rfl | rfl
  · have hm1 : 291 < m := sq_lt (by norm_num; omega)
    have hm2 : m < 312 := sq_lt (by norm_num; omega)
    have hme : Even m := (Nat.even_pow.mp hev).1
    have hm3 : m ≤ 310 := by
      obtain ⟨t, ht⟩ := hme
      omega
    have hodd : ¬ Even ((m + 1) ^ 2) := by
      rw [Nat.even_pow]
      rintro ⟨h, _⟩
      obtain ⟨t, ht⟩ := hme
      obtain ⟨s, hs⟩ := h
      omega
    have hlt : m ^ 2 < (m + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hub : (m + 1) ^ 2 ≤ 96721 := by
      calc (m + 1) ^ 2 ≤ 311 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 96721 := by norm_num
    rcases lt_trichotomy (m ^ 2 + g) ((m + 1) ^ 2) with hc | hc | hc
    · rcases pp_char (m ^ 2 + g) (by omega) (by omega) hpn2 with ⟨k, hk⟩ | hk | hk
      · have : m < k := sq_lt (by omega)
        have : k < m + 1 := sq_lt (by omega)
        omega
      · rw [hk] at hev2
        exact absurd hev2 (by decide)
      · omega
    · rw [hc] at hev2
      exact hodd hev2
    · exact hbet ((m + 1) ^ 2) hlt hc ⟨m + 1, 2, by omega, le_refl _, rfl⟩
  · exact absurd hev (by decide)
  · omega

end A8A387890

theorem OMA.solution : OMA.R_oeis_a387890_R1.H1 := by
  unfold OMA.R_oeis_a387890_R1.H1 OMA.S_oeis_a387890.DescentTo
  exact ⟨85184, 97336, 80, by norm_num, by norm_num, A8A387890.gap1, A8A387890.gap2,
    A8A387890.no_mid⟩
