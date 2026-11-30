import OMAReductions.R_Erdos396_erdos_396_R24

open Nat

namespace A5Erdos396R24

lemma v_fact (p m : ℕ) (hp : p.Prime) :
    (p - 1) * (m !).factorization p + (p.digits m).sum = m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  have := Nat.digit_sum_le p m
  omega

lemma v_cb (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum = 2 * (p.digits n).sum := by
  have h1 := v_fact p (2 * n) hp
  have h2 := v_fact p n hp
  have hmul : (2 * n)! = n.centralBinom * (n ! * n !) := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)]
    have : 2 * n - n = n := by omega
    rw [this]
    ring
  have hf : ((2 * n)!).factorization p =
      (n.centralBinom).factorization p + 2 * (n !).factorization p := by
    rw [hmul, Nat.factorization_mul (Nat.centralBinom_pos n).ne' (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply]
    ring
  rw [hf, mul_add] at h1
  have h3 : (p - 1) * (2 * (n !).factorization p) = 2 * ((p - 1) * (n !).factorization p) := by ring
  rw [h3] at h1
  omega

lemma s_double (u : ℕ) : (Nat.digits 2 (2 * u)).sum = (Nat.digits 2 u).sum := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * u)]
    have h1 : (2 * u) % 2 = 0 := by omega
    have h2 : (2 * u) / 2 = u := by omega
    rw [h1, h2, List.sum_cons, zero_add]

lemma s_odd (u : ℕ) : (Nat.digits 2 (2 * u + 1)).sum = (Nat.digits 2 u).sum + 1 := by
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * u + 1)]
  have h1 : (2 * u + 1) % 2 = 1 := by omega
  have h2 : (2 * u + 1) / 2 = u := by omega
  rw [h1, h2, List.sum_cons]
  omega

lemma vcb2 (n : ℕ) : (n.centralBinom).factorization 2 = (Nat.digits 2 n).sum := by
  have h := v_cb 2 n Nat.prime_two
  rw [s_double] at h
  norm_num at h
  omega

lemma vf2 (m : ℕ) : (m !).factorization 2 + (Nat.digits 2 m).sum = m := by
  have h := v_fact 2 m Nat.prime_two
  norm_num at h
  exact h

lemma s_mersenne (r q : ℕ) (hq : 0 < q) :
    (Nat.digits 2 (2 ^ r * q - 1)).sum = r + (Nat.digits 2 (q - 1)).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos : 0 < 2 ^ r * q := by positivity
    have e1 : 2 ^ (r + 1) * q = 2 * (2 ^ r * q) := by ring
    have e : 2 ^ (r + 1) * q - 1 = 2 * (2 ^ r * q - 1) + 1 := by omega
    rw [e, s_odd, ih]
    omega

lemma mod_pred (n P t : ℕ) (hP : 0 < P) (ht : n + 1 = P * t) : n % P = P - 1 := by
  rcases t with _ | u
  · simp at ht
  · have e : n = P * u + (P - 1) := by
      have : P * (u + 1) = P * u + P := by ring
      omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

lemma v_choose (k n : ℕ) (hk : k < n) (hd : 2 ^ (k + 1) ∣ n + 1) :
    (n.choose (k + 1)).factorization 2 = 0 := by
  rw [Nat.factorization_choose Nat.prime_two (by omega : k + 1 ≤ n)
    (Nat.lt_succ_self (Nat.log 2 n))]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  have hKlt : k + 1 < 2 ^ (k + 1) := (k + 1).lt_two_pow_self
  have hP : 0 < 2 ^ i := by positivity
  obtain ⟨t, ht⟩ := hd
  have ham : (k + 1) % 2 ^ i ≤ n % 2 ^ i := by
    rcases le_or_gt i (k + 1) with hiK | hiK
    · have hPd : 2 ^ i ∣ n + 1 := (pow_dvd_pow 2 hiK).trans ⟨t, ht⟩
      obtain ⟨u, hu⟩ := hPd
      rw [mod_pred n (2 ^ i) u hP hu]
      have := Nat.mod_lt (k + 1) hP
      omega
    · have hKP : k + 1 < 2 ^ i :=
        lt_of_lt_of_le hKlt (Nat.pow_le_pow_right (by norm_num) hiK.le)
      rw [Nat.mod_eq_of_lt hKP]
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ i := pow_dvd_pow 2 hiK.le
      have h1 : (n % 2 ^ i) % 2 ^ (k + 1) = n % 2 ^ (k + 1) := Nat.mod_mod_of_dvd n hdvd
      have h2 : n % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := mod_pred n _ t (by positivity) ht
      have h3 : (n % 2 ^ i) % 2 ^ (k + 1) ≤ n % 2 ^ i := Nat.mod_le _ _
      omega
  have hsum : ((k + 1) % 2 ^ i + (n - (k + 1)) % 2 ^ i) % 2 ^ i = n % 2 ^ i := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' (by omega : k + 1 ≤ n)]
  have ha := Nat.mod_lt (k + 1) hP
  have hc := Nat.mod_lt (n - (k + 1)) hP
  intro hcon
  have hm : ((k + 1) % 2 ^ i + (n - (k + 1)) % 2 ^ i) % 2 ^ i =
      (k + 1) % 2 ^ i + (n - (k + 1)) % 2 ^ i - 2 ^ i := by
    rw [Nat.mod_eq_sub_mod hcon, Nat.mod_eq_of_lt (by omega)]
  omega

end A5Erdos396R24

open A5Erdos396R24 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R24.H1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have := vf2 n
    rw [vcb2]
    omega
  · intro u
    refine ⟨?_, ?_⟩
    · rw [vcb2, vcb2, s_double]
    · rw [vcb2, vcb2, s_odd]
  · intro m hm
    rw [vcb2]
    have := Fact.mk Nat.prime_two
    have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := 2) (by omega : m ≠ 0)
    have h2 := vf2 m
    rw [Nat.factorization_def _ Nat.prime_two] at h2
    norm_num at h1
    omega
  · intro r q hq
    rw [vcb2, vcb2, s_mersenne r q hq]
  · intro k n hk hd
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne',
      Finsupp.add_apply, v_choose k n hk hd, add_zero]
