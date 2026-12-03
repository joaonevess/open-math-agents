import OMAStatements.S_mo_471767

namespace ZetaAux

def tbl : List ℤ := [
    1, 1, 3, 1, 7, 3, 7, 1, 15, 7, 17, 3, 31, 7, 15, 1, 31, 15, 37, 7, 69, 17, 37, 3, 115, 31, 69, 7,
    115, 15, 31, 1, 63, 31, 77, 15, 145, 37, 81, 7, 245, 69, 155, 17, 261, 37, 77, 3, 391, 115, 261, 31,
    445, 69, 145, 7, 675, 115, 245, 15, 391, 31, 63, 1, 127, 63, 157, 31, 297, 77, 169, 15, 505, 145,
    327, 37, 553, 81, 169, 7, 813, 245, 559, 69, 959, 155, 327, 17, 1465, 261, 559, 37, 897, 77, 157, 3,
    1267, 391, 897, 115, 1549, 261, 553, 31, 2385, 445, 959, 69, 1549, 145, 297, 7, 3451, 675, 1465,
    115, 2385, 245, 505, 15, 3451, 391, 813, 31, 1267, 63, 127, 1, 255, 127, 317, 63, 601, 157, 345, 31,
    1025, 297, 671, 77, 1137, 169, 353, 15, 1657, 505, 1155, 145, 1987, 327, 691, 37, 3045, 553, 1187,
    81, 1909, 169, 345, 7, 2597, 813, 1871, 245, 3243, 559, 1187, 69, 5015, 959, 2073, 155, 3359, 327,
    671, 17, 7293, 1465, 3191, 261, 5215, 559, 1155, 37, 7577, 897, 1871, 77, 2925, 157, 317, 3, 3991,
    1267, 2925, 391, 5089, 897, 1909, 115, 7905, 1549, 3359, 261, 5461, 553, 1137, 31, 11557, 2385,
    5215, 445, 8559, 959, 1987, 69, 12493, 1549, 3243, 145, 5089, 297, 601, 7, 16275, 3451, 7577, 675,
    12493, 1465, 3045, 115, 18329, 2385, 5015, 245, 7905, 505, 1025, 15, 25231, 3451, 7293, 391, 11557,
    813, 1657, 31, 16275, 1267, 2597, 63, 3991, 127, 255, 1]

theorem tbl_rec : ∀ m < 8, ∀ k < 128, 2 ^ m * (2 * k + 1) < 256 →
    tbl.getD (2 ^ m * (2 * k + 1)) 0 =
      ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℤ) * tbl.getD (2 ^ j * k) 0 := by
  decide +kernel

theorem tbl_b : ∀ n < 256, OMA.S_mo_471767.b n = tbl.getD n 0 := by
  decide +kernel

theorem key (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hrec : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℤ) * a (2 ^ j * k)) :
    ∀ n, n < 256 → a n = tbl.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [h0]; decide
    · obtain ⟨m, k, hodd, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
      obtain ⟨k', rfl⟩ := hodd
      have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
      have hk' : k' < 128 := by
        have : 2 * k' + 1 ≤ 2 ^ m * (2 * k' + 1) := Nat.le_mul_of_pos_left _ hpow
        omega
      have hm : m < 8 := by
        by_contra hcon
        have h1 : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ m ≤ 2 ^ m * (2 * k' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      subst hnm
      rw [hrec m k', tbl_rec m hm k' hk' hn]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
      have hlt : 2 ^ j * k' < 2 ^ m * (2 * k' + 1) := by
        have h1 : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hj'
        have h2 : 2 ^ j * k' ≤ 2 ^ m * k' := Nat.mul_le_mul_right _ h1
        have h3 : 2 ^ m * k' < 2 ^ m * (2 * k' + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpow
        omega
      rw [ih _ hlt (by omega)]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_471767.main := by
  intro a h0 hrec n hn
  rw [ZetaAux.tbl_b n hn, ZetaAux.key a h0 hrec n hn]
