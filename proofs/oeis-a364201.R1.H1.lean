import OMAReductions.R_oeis_a364201_R1

namespace A7A364201

open OMA.S_oeis_a364201

theorem len_eq (x k : ℕ) (h1 : 2 ^ k ≤ x) (h2 : x < 2 ^ (k + 1)) :
    (Nat.digits 2 x).length = k + 1 := by
  have hx : x ≠ 0 := by
    have := Nat.one_le_two_pow (n := k)
    omega
  rw [Nat.length_digits 2 x (by norm_num) hx, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

theorem bin_cat (t x : ℕ) :
    bin (x + 2 ^ (Nat.digits 2 x).length * t) = bin t ++ bin x := by
  unfold bin
  rw [← Nat.digits_append_digits (by norm_num), List.reverse_append]

theorem bin_split (x y b : ℕ) (hx : 0 < x) (hy : y < 2 ^ b) :
    ∃ rest : List ℕ, bin (y + 2 ^ b * x) = bin x ++ rest := by
  have hylen : (Nat.digits 2 y).length ≤ b := (Nat.digits_length_le_iff (by norm_num) y).mpr hy
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (k := b - (Nat.digits 2 y).length)
    (m := x) (n := y) (by norm_num) hx
  rw [show (Nat.digits 2 y).length + (b - (Nat.digits 2 y).length) = b by omega] at h
  refine ⟨List.replicate (b - (Nat.digits 2 y).length) 0 ++ (Nat.digits 2 y).reverse, ?_⟩
  unfold bin
  rw [← h]
  simp [List.reverse_append, List.append_assoc]

end A7A364201

open OMA.S_oeis_a364201 A7A364201 in
theorem OMA.solution : OMA.R_oeis_a364201_R1.H1 := by
  intro L hL
  rcases List.eq_nil_or_concat L with rfl | ⟨L', t, rfl⟩
  · refine ⟨1, by norm_num, by simp, ?_⟩
    simp [bin]
  rw [List.concat_eq_append] at hL ⊢
  have ht : 0 < t := hL t (by simp)
  set S := (L' ++ [t]).sum with hSdef
  have htS : t ≤ S := List.le_sum_of_mem (by simp)
  have hS : 0 < S := by omega
  set b := (Nat.digits 2 t).length with hbdef
  have htb : t < 2 ^ b := Nat.lt_base_pow_length_digits (by norm_num)
  have htb' : 2 ^ b ≤ 2 * t := Nat.base_pow_length_digits_le 2 t (by norm_num) ht.ne'
  set P := 2 ^ b with hP
  set Q := 2 ^ S with hQ
  have hSQ : S < Q := Nat.lt_two_pow_self
  have hP2 : 2 ≤ P := by omega
  set D := t * (2 * Q) - S with hD
  set x := D / (P - 1) with hx
  set y := D % (P - 1) with hy
  have hdm : (P - 1) * x + y = D := Nat.div_add_mod D (P - 1)
  have hylt : y < P - 1 := Nat.mod_lt _ (by omega)
  have htQ : t * (2 * Q) = 2 * (t * Q) := by ring
  have hQt : Q ≤ t * Q := Nat.le_mul_of_pos_left Q ht
  have hxlt : x < 2 * Q := by
    rw [hx, Nat.div_lt_iff_lt_mul (by omega)]
    have : t * (2 * Q) ≤ (P - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
    rw [mul_comm (2 * Q)]
    omega
  have hxge : Q ≤ x := by
    rw [hx, Nat.le_div_iff_mul_le (by omega)]
    have h1 : Q * P ≤ Q * (2 * t) := Nat.mul_le_mul_left Q htb'
    have h2 : Q * (P - 1) = Q * P - Q := Nat.mul_sub_one Q P
    have h3 : Q * (2 * t) = 2 * (t * Q) := by ring
    have h4 : Q ≤ Q * P := Nat.le_mul_of_pos_right Q (by omega)
    omega
  have hxlen : (Nat.digits 2 x).length = S + 1 :=
    len_eq x S hxge (by rw [pow_succ]; omega)
  have hxpos : 0 < x := by
    have : 0 < Q := Nat.two_pow_pos S
    omega
  have hsum : S + (y + P * x) = x + 2 ^ (Nat.digits 2 x).length * t := by
    rw [hxlen, pow_succ]
    have h1 : (P - 1) * x = P * x - x := Nat.sub_one_mul P x
    have h2 : x ≤ P * x := Nat.le_mul_of_pos_left x (by omega)
    have h3 : 2 ^ S * 2 * t = 2 * (t * Q) := by rw [← hQ]; ring
    have h4 : S ≤ t * (2 * Q) := by omega
    omega
  obtain ⟨rest, hrest⟩ := bin_split x y b hxpos (by omega)
  refine ⟨y + P * x, by omega, ?_, ?_⟩
  · intro hmem
    have hle : y + P * x ≤ S := List.le_sum_of_mem hmem
    have : x ≤ P * x := Nat.le_mul_of_pos_left x (by omega)
    omega
  · rw [hsum, bin_cat]
    refine ⟨L'.flatMap bin, rest, ?_⟩
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hP, hrest]
    simp [List.append_assoc]
