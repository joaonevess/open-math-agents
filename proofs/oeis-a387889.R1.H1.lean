import OMAReductions.R_oeis_a387889_R1

namespace A8A387889

open OMA.S_oeis_a387889

lemma sq_lt {k m : ℕ} (h : k ^ 2 < m ^ 2) : k < m := by
  by_contra hc
  have := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 2
  omega

lemma pp_char (n : ℕ) (h1 : 1331 < n) (h2 : n < 2197) (hp : PerfectPower n) :
    (∃ m, n = m ^ 2) ∨ n = 1728 ∨ n = 2048 ∨ n = 2187 := by
  obtain ⟨b, e, hb, he, rfl⟩ := hp
  rcases Nat.lt_or_ge e 3 with he3 | he3
  · left
    exact ⟨b, by rw [show e = 2 by omega]⟩
  right
  have hb2 : b < 13 := by
    by_contra hc
    have h1' : 13 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 3
    have h2' : b ^ 3 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he3
    norm_num at h1'
    omega
  have he2 : e < 12 := by
    by_contra hc
    have h1' : 2 ^ 12 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hc)
    have h2' : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    norm_num at h1'
    omega
  interval_cases b <;> interval_cases e <;> (revert h1 h2; norm_num)

lemma gap1 : GapAt 1331 38 := by
  refine ⟨by decide, by decide, by norm_num, ⟨11, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨37, 2, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro n h1 h2 hp
  rcases pp_char n h1 (by omega) hp with ⟨m, rfl⟩ | rfl | rfl | rfl
  · have hm1 : 36 < m := sq_lt (by norm_num; omega)
    have hm2 : m < 37 := sq_lt (by norm_num; omega)
    omega
  · omega
  · omega
  · omega

lemma gap2 : GapAt 2187 10 := by
  refine ⟨by decide, by decide, by norm_num, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩,
    ⟨13, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro n h1 h2 hp
  rcases pp_char n (by omega) (by omega) hp with ⟨m, rfl⟩ | rfl | rfl | rfl
  · have hm1 : 46 < m := sq_lt (by norm_num; omega)
    have hm2 : m < 47 := sq_lt (by norm_num; omega)
    omega
  · omega
  · omega
  · omega

lemma no_mid : ∀ n : ℕ, 1331 < n → n < 2187 → ∀ g, ¬ GapAt n g := by
  intro n h1 h2 g hg
  obtain ⟨hod, hod2, _, hpn, hpn2, hbet⟩ := hg
  rcases pp_char n h1 (by omega) hpn with ⟨m, rfl⟩ | rfl | rfl | rfl
  · have hm1 : 36 < m := sq_lt (by norm_num; omega)
    have hm2 : m < 47 := sq_lt (by norm_num; omega)
    have hmo : Odd m := by
      rcases Nat.even_or_odd m with h | h
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hod) (Nat.even_pow.mpr ⟨h, by norm_num⟩)
      · exact h
    have hm3 : m ≤ 45 := by
      obtain ⟨t, ht⟩ := hmo
      omega
    have hev : ¬ Odd ((m + 1) ^ 2) := by
      apply Nat.not_odd_iff_even.mpr
      apply Nat.even_pow.mpr
      refine ⟨?_, by norm_num⟩
      obtain ⟨t, ht⟩ := hmo
      exact ⟨t + 1, by omega⟩
    have hlt : m ^ 2 < (m + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hub : (m + 1) ^ 2 ≤ 2116 := by
      calc (m + 1) ^ 2 ≤ 46 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 2116 := by norm_num
    rcases lt_trichotomy (m ^ 2 + g) ((m + 1) ^ 2) with hc | hc | hc
    · rcases pp_char (m ^ 2 + g) (by omega) (by omega) hpn2 with ⟨k, hk⟩ | hk | hk | hk
      · have : m < k := sq_lt (by omega)
        have : k < m + 1 := sq_lt (by omega)
        omega
      · rw [hk] at hod2
        exact absurd hod2 (by decide)
      · rw [hk] at hod2
        exact absurd hod2 (by decide)
      · omega
    · rw [hc] at hod2
      exact hev hod2
    · exact hbet ((m + 1) ^ 2) hlt hc ⟨m + 1, 2, by omega, le_refl _, rfl⟩
  · exact absurd hod (by decide)
  · exact absurd hod (by decide)
  · omega

end A8A387889

theorem OMA.solution : OMA.R_oeis_a387889_R1.H1 := by
  unfold OMA.R_oeis_a387889_R1.H1 OMA.S_oeis_a387889.DescentTo
  exact ⟨1331, 2187, 38, by norm_num, by norm_num, A8A387889.gap1, A8A387889.gap2,
    A8A387889.no_mid⟩
