import OMAStatements.S_oeis_a062647

namespace ZetaAux
open OMA.S_oeis_a062647

lemma gap_lt_succ (d : ℕ) : gap d < gap (d + 1) := by
  unfold gap
  have h1 : 80 ^ d ≤ 81 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have h2 : 0 < 80 ^ d := by positivity
  rw [pow_succ, pow_succ]
  omega

lemma gap_mono : StrictMono gap := strictMono_nat_of_lt_succ gap_lt_succ


lemma gap_zero : gap 0 = 0 := by simp [gap]

lemma gap_two : gap 2 = 161 := by norm_num [gap]

lemma main_aux (k : ℕ) (hq : (gap k).Prime) : ∃ n : ℕ, 0 < n ∧ gap k = 2 * n * k + 1 := by
  obtain ⟨q, hqd⟩ : ∃ q, q = gap k := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [gap_zero] at hqd
      subst hqd
      exact absurd hq (by norm_num)
    · exact h
  have : Fact q.Prime := ⟨hq⟩
  have hsub : 80 ^ k ≤ 81 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hdvd : q ∣ 81 ^ k - 80 ^ k := by rw [hqd]; exact dvd_rfl
  have h0 : ((81 ^ k - 80 ^ k : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  rw [Nat.cast_sub hsub] at h0
  push_cast at h0
  have h81 : (81 : ZMod q) ^ k = 80 ^ k := sub_eq_zero.1 h0
  have h80 : (80 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hk0.ne'] at h81
    have h81' : (81 : ZMod q) = 0 := (pow_eq_zero_iff hk0.ne').1 h81
    have h1 : (81 : ZMod q) - 80 = 1 := by norm_num
    rw [h81', h] at h1
    simp at h1
  have hx : ((81 : ZMod q) / 80) ^ k = 1 := by
    rw [div_pow, h81]
    exact div_self (pow_ne_zero _ h80)
  have hx0 : ((81 : ZMod q) / 80) ≠ 0 := by
    intro h
    rw [h, zero_pow hk0.ne'] at hx
    exact zero_ne_one hx
  have hdk : orderOf ((81 : ZMod q) / 80) ∣ k := orderOf_dvd_of_pow_eq_one hx
  have hdpos : 0 < orderOf ((81 : ZMod q) / 80) := Nat.pos_of_dvd_of_pos hdk hk0
  have hxd := pow_orderOf_eq_one ((81 : ZMod q) / 80)
  obtain ⟨d, hd⟩ : ∃ d, d = orderOf ((81 : ZMod q) / 80) := ⟨_, rfl⟩
  rw [← hd] at hdk hdpos hxd
  have h81d : (81 : ZMod q) ^ d = 80 ^ d := by
    rw [div_pow] at hxd
    exact (div_eq_one_iff_eq (pow_ne_zero _ h80)).1 hxd
  have hsubd : 80 ^ d ≤ 81 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have hqd2 : q ∣ 81 ^ d - 80 ^ d := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub hsubd]
    push_cast
    rw [h81d]
    exact sub_self _
  have hgd : 0 < gap d := by
    have := gap_mono hdpos
    rw [gap_zero] at this
    exact this
  have hqle : q ≤ gap d := Nat.le_of_dvd hgd hqd2
  have hdle : d ≤ k := Nat.le_of_dvd hk0 hdk
  have hdk' : d = k := by
    by_contra hne
    have hlt : d < k := lt_of_le_of_ne hdle hne
    have := gap_mono hlt
    omega
  have hkq : k ∣ q - 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one hx0
    rw [← hd, hdk'] at h
    exact h
  have hodd : Odd q := by
    have hk1 : 80 ^ k % 2 = 0 := by
      have : 80 ^ k = 80 * 80 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    have hk2 : 81 ^ k % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [hqd]
    unfold gap
    rw [Nat.odd_iff]
    omega
  have h2 : 2 ∣ q - 1 := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  have h2k : 2 * k ∣ q - 1 := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | hkodd
    · exfalso
      have hdiv : 81 ^ 2 - 80 ^ 2 ∣ (81 ^ 2) ^ j - (80 ^ 2) ^ j := Nat.sub_dvd_pow_sub_pow _ _ _
      rw [← pow_mul, ← pow_mul] at hdiv
      have hkj : 2 * j = k := by omega
      rw [hkj] at hdiv
      have h7 : 7 ∣ q := by
        have : 7 ∣ 81 ^ 2 - 80 ^ 2 := by norm_num
        rw [hqd]
        exact this.trans hdiv
      have h7q : 7 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).1 h7
      have hk2 : 2 ≤ k := by omega
      have := gap_mono.monotone hk2
      rw [gap_two] at this
      omega
    · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_two_left).2 hkodd) h2 hkq
  obtain ⟨n, hn⟩ := h2k
  have hq2 := hq.two_le
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hn
      omega
    · exact h
  refine ⟨n, hnpos, ?_⟩
  have e : 2 * n * k = 2 * k * n := by ring
  rw [e]
  omega

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a062647.main := by
  intro k p hq hp hdvd
  have hpq : p = OMA.S_oeis_a062647.gap k := (Nat.prime_dvd_prime_iff_eq hp hq).1 hdvd
  subst hpq
  exact ZetaAux.main_aux k hq
