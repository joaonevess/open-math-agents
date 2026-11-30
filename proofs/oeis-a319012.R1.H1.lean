import OMAReductions.R_oeis_a319012_R1
import Mathlib

/-!
Finite range `1 ≤ n ≤ 16`. `Nat.nth Nat.Prime k` is identified for `k < 256` through
`Nat.nth_count`: a kernel-checked table of the first 256 primes, each certified prime by trial
division below `41` (valid below `41 ^ 2`) and with its prime count computed by the same test.
The 16 sums are then evaluated, `a 2 = 9` and `a 3 = 36` are squares, and every other value lies
strictly between two consecutive squares.
-/

namespace A8A319012

/-- Trial division by every `m < 41`; correct below `41 ^ 2`. -/
def pb (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 41).all (fun m => decide (m < 2) || decide (n ≤ m) || n % m != 0)

lemma pb_iff (n : ℕ) (hn : n < 1681) : pb n = true ↔ n.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt h2).1 hnp
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have h2m := hmp.two_le
    have h41 : n.minFac < 41 := by nlinarith
    have := hall n.minFac h41
    have hd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    omega
  · intro hp
    refine ⟨hp.two_le, fun m _ => ?_⟩
    by_cases hm2 : m < 2
    · exact Or.inl (Or.inl hm2)
    by_cases hmn : n ≤ m
    · exact Or.inl (Or.inr hmn)
    right
    intro h0
    have hdvd : m ∣ n := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd m hdvd with h | h <;> omega

def cnt : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt n + if pb n then 1 else 0

lemma cnt_eq (n : ℕ) (hn : n ≤ 1681) : cnt n = Nat.count Nat.Prime n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt, Nat.count_succ, ih (by omega)]
    congr 1
    by_cases h : n.Prime
    · rw [if_pos ((pb_iff n (by omega)).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((pb_iff n (by omega)).1 h')), if_neg h]

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]

theorem L_ok : ∀ k < 256, pb (L.getD k 0) = true ∧ L.getD k 0 < 1681 ∧ cnt (L.getD k 0) = k := by
  decide +kernel

lemma nth_eq (k : ℕ) (hk : k < 256) : Nat.nth Nat.Prime k = L.getD k 0 := by
  obtain ⟨hp, hlt, hc⟩ := L_ok k hk
  have := Nat.nth_count ((pb_iff _ hlt).1 hp)
  rw [← cnt_eq _ hlt.le, hc] at this
  exact this

lemma a_eq (n : ℕ) (hn : n ≤ 16) : OMA.S_oeis_a319012.a n =
    ∑ i ∈ Finset.Icc 1 n, L.getD (n * (i - 1) + i - 1) 0 := by
  unfold OMA.S_oeis_a319012.a
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Icc] at hi
  apply nth_eq
  have : n * (i - 1) ≤ 16 * 15 := Nat.mul_le_mul hn (by omega)
  omega

lemma not_sq (V k : ℕ) (h1 : k * k < V) (h2 : V < (k + 1) * (k + 1)) : ¬ IsSquare V := by
  rintro ⟨r, rfl⟩
  have hkr : k < r := by
    by_contra h
    have h := Nat.le_of_not_lt h
    have := Nat.mul_le_mul h h
    omega
  have hrk : r < k + 1 := by
    by_contra h
    have h := Nat.le_of_not_lt h
    have := Nat.mul_le_mul h h
    omega
  omega

theorem sol : ∀ n : ℕ, 1 ≤ n → n ≤ 16 → (IsSquare (OMA.S_oeis_a319012.a n) ↔ n = 2 ∨ n = 3) := by
  intro n h1 h16
  rw [a_eq n h16]
  interval_cases n
  · rw [show (∑ i ∈ Finset.Icc 1 1, L.getD (1 * (i - 1) + i - 1) 0) = 2 by decide]
    exact iff_of_false (not_sq 2 1 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 2, L.getD (2 * (i - 1) + i - 1) 0) = 9 by decide]
    exact iff_of_true ⟨3, rfl⟩ (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 3, L.getD (3 * (i - 1) + i - 1) 0) = 36 by decide]
    exact iff_of_true ⟨6, rfl⟩ (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 4, L.getD (4 * (i - 1) + i - 1) 0) = 99 by decide]
    exact iff_of_false (not_sq 99 9 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 5, L.getD (5 * (i - 1) + i - 1) 0) = 224 by decide]
    exact iff_of_false (not_sq 224 14 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 6, L.getD (6 * (i - 1) + i - 1) 0) = 407 by decide]
    exact iff_of_false (not_sq 407 20 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 7, L.getD (7 * (i - 1) + i - 1) 0) = 724 by decide]
    exact iff_of_false (not_sq 724 26 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 8, L.getD (8 * (i - 1) + i - 1) 0) = 1129 by decide]
    exact iff_of_false (not_sq 1129 33 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 9, L.getD (9 * (i - 1) + i - 1) 0) = 1700 by decide]
    exact iff_of_false (not_sq 1700 41 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 10, L.getD (10 * (i - 1) + i - 1) 0) = 2451 by decide]
    exact iff_of_false (not_sq 2451 49 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 11, L.getD (11 * (i - 1) + i - 1) 0) = 3382 by decide]
    exact iff_of_false (not_sq 3382 58 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 12, L.getD (12 * (i - 1) + i - 1) 0) = 4543 by decide]
    exact iff_of_false (not_sq 4543 67 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 13, L.getD (13 * (i - 1) + i - 1) 0) = 5986 by decide]
    exact iff_of_false (not_sq 5986 77 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 14, L.getD (14 * (i - 1) + i - 1) 0) = 7661 by decide]
    exact iff_of_false (not_sq 7661 87 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 15, L.getD (15 * (i - 1) + i - 1) 0) = 9724 by decide]
    exact iff_of_false (not_sq 9724 98 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (∑ i ∈ Finset.Icc 1 16, L.getD (16 * (i - 1) + i - 1) 0) = 12041 by decide]
    exact iff_of_false (not_sq 12041 109 (by norm_num) (by norm_num)) (by norm_num)

end A8A319012

theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 := A8A319012.sol
