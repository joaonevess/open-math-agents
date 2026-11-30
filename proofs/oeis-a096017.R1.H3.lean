import OMAReductions.R_oeis_a096017_R1

namespace A8A096017

open Finset

def toMask (l : List ℕ) : ℕ := l.foldr (fun e acc => acc ||| (1 <<< e)) 0

lemma testBit_toMask (l : List ℕ) (n : ℕ) : (toMask l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [toMask]
  | cons e l ih =>
    simp only [toMask, List.foldr_cons] at ih ⊢
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, List.mem_cons]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inr h
      · exact Or.inl (by omega)
    · rintro (h | h)
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl h

def sqB : ℕ := toMask ((List.range 46).map (fun c => c ^ 2))

lemma sqB_iff (r : ℕ) : sqB.testBit r = true ↔ ∃ c < 46, c ^ 2 = r := by
  rw [sqB, testBit_toMask]
  simp [List.mem_map, List.mem_range]

def Q (n a b : ℕ) : Bool :=
  decide (a < b) && (decide (b ^ 2 < n - a ^ 2 - b ^ 2) && sqB.testBit (n - a ^ 2 - b ^ 2))

lemma P_iff (n a b : ℕ) (hn : n ≤ 2062) :
    (a < b ∧ b < Nat.sqrt (n - a ^ 2 - b ^ 2) ∧
      a ^ 2 + b ^ 2 + Nat.sqrt (n - a ^ 2 - b ^ 2) ^ 2 = n) ↔ Q n a b = true := by
  simp only [Q, Bool.and_eq_true, decide_eq_true_eq, sqB_iff]
  constructor
  · rintro ⟨hab, hbc, heq⟩
    have hr : n - a ^ 2 - b ^ 2 = Nat.sqrt (n - a ^ 2 - b ^ 2) ^ 2 := by omega
    refine ⟨hab, ?_, Nat.sqrt (n - a ^ 2 - b ^ 2), ?_, hr.symm⟩
    · rw [hr]
      exact Nat.pow_lt_pow_left hbc (by norm_num)
    · by_contra h
      have : 46 ^ 2 ≤ Nat.sqrt (n - a ^ 2 - b ^ 2) ^ 2 := Nat.pow_le_pow_left (not_lt.mp h) 2
      omega
  · rintro ⟨hab, hb, c, _, hc⟩
    have hsum : a ^ 2 + b ^ 2 + c ^ 2 = n := by omega
    rw [← hc, Nat.sqrt_eq']
    refine ⟨hab, ?_, hsum⟩
    rw [← hc] at hb
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp hb

lemma sq_ge {x k : ℕ} (h : k ≤ x) : k ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h 2

lemma filt_eq (n : ℕ) (hn : n ≤ 2062) :
    ((Finset.Icc 1 n.sqrt) ×ˢ (Finset.Icc 1 n.sqrt)).filter (fun p : ℕ × ℕ =>
      let c := Nat.sqrt (n - p.1 ^ 2 - p.2 ^ 2)
      p.1 < p.2 ∧ p.2 < c ∧ p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = n) =
    ((Ioc 0 26) ×ˢ (Ioc 0 32)).filter (fun p : ℕ × ℕ => Q n p.1 p.2 = true) := by
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_Icc, mem_Ioc]
  rw [P_iff n a b hn]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hq⟩
    obtain ⟨hab, hbc, heq⟩ := (P_iff n a b hn).mpr hq
    refine ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, hq⟩
    · by_contra h
      have h1 := sq_ge (show 27 ≤ a by omega)
      have h2 := sq_ge (show 28 ≤ b by omega)
      have h3 := sq_ge (show 29 ≤ Nat.sqrt (n - a ^ 2 - b ^ 2) by omega)
      omega
    · by_contra h
      have h2 := sq_ge (show 33 ≤ b by omega)
      have h3 := sq_ge (show 34 ≤ Nat.sqrt (n - a ^ 2 - b ^ 2) by omega)
      omega
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hq⟩
    obtain ⟨hab, hbc, heq⟩ := (P_iff n a b hn).mpr hq
    refine ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, hq⟩
    · exact Nat.le_sqrt'.mpr (by omega)
    · exact Nat.le_sqrt'.mpr (by omega)

def cB (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cB n a k + (if Q n a (k + 1) = true then 1 else 0)

lemma cB_eq (n a k : ℕ) : cB n a k = ∑ b ∈ Ioc 0 k, (if Q n a b = true then 1 else 0) := by
  induction k with
  | zero => simp [cB]
  | succ k ih => rw [cB, ih, Finset.sum_Ioc_succ_top (Nat.zero_le k)]

def cA (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cA n k + cB n (k + 1) 32

lemma cA_eq (n k : ℕ) : cA n k = ∑ a ∈ Ioc 0 k, cB n a 32 := by
  induction k with
  | zero => simp [cA]
  | succ k ih => rw [cA, ih, Finset.sum_Ioc_succ_top (Nat.zero_le k)]

lemma card_eq (n : ℕ) :
    (((Ioc 0 26) ×ˢ (Ioc 0 32)).filter (fun p : ℕ × ℕ => Q n p.1 p.2 = true)).card = cA n 26 := by
  rw [card_filter, sum_product, cA_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [cB_eq]

def Slist : List ℕ := [14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507]

def test (n : ℕ) : Bool := (n % 4 != 0 && cA n 26 == 1) == decide (n ∈ Slist)

def okR (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okR lo k && test (lo + k)

lemma okR_sound (lo : ℕ) : ∀ K, okR lo K = true → ∀ n, lo ≤ n → n < lo + K → test n = true := by
  intro K
  induction K with
  | zero => intro _ n h1 h2; omega
  | succ K ih =>
    intro h n h1 h2
    simp only [okR, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + K) with h' | h'
    · exact ih h.1 n h1 h'
    · have e : n = lo + K := by omega
      rw [e]
      exact h.2

lemma k0 : okR 0 200 = true := by decide +kernel

lemma k1 : okR 200 200 = true := by decide +kernel

lemma k2 : okR 400 200 = true := by decide +kernel

lemma k3 : okR 600 200 = true := by decide +kernel

lemma k4 : okR 800 200 = true := by decide +kernel

lemma k5 : okR 1000 200 = true := by decide +kernel

lemma k6 : okR 1200 200 = true := by decide +kernel

lemma k7 : okR 1400 200 = true := by decide +kernel

lemma k8 : okR 1600 200 = true := by decide +kernel

lemma k9 : okR 1800 200 = true := by decide +kernel

lemma k10 : okR 2000 63 = true := by decide +kernel

lemma all_test (n : ℕ) (hn : n ≤ 2062) : test n = true := by
  rcases Nat.lt_or_ge n 200 with h0 | h0
  · exact okR_sound 0 200 k0 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 400 with h1 | h1
  · exact okR_sound 200 200 k1 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 600 with h2 | h2
  · exact okR_sound 400 200 k2 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 800 with h3 | h3
  · exact okR_sound 600 200 k3 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1000 with h4 | h4
  · exact okR_sound 800 200 k4 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1200 with h5 | h5
  · exact okR_sound 1000 200 k5 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1400 with h6 | h6
  · exact okR_sound 1200 200 k6 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1600 with h7 | h7
  · exact okR_sound 1400 200 k7 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 1800 with h8 | h8
  · exact okR_sound 1600 200 k8 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 2000 with h9 | h9
  · exact okR_sound 1800 200 k9 n (by omega) (by omega)
  exact okR_sound 2000 63 k10 n (by omega) (by omega)

theorem h3 : OMA.R_oeis_a096017_R1.H3 := by
  intro n hn
  rw [filt_eq n hn, card_eq n]
  have h := all_test n hn
  simp only [test] at h
  have key : (¬ 4 ∣ n ∧ cA n 26 = 1) ↔ n ∈ Slist := by
    rw [Nat.dvd_iff_mod_eq_zero]
    cases hm : (n % 4 != 0 && cA n 26 == 1) <;> cases hs : decide (n ∈ Slist) <;>
      simp_all
  rw [key]
  simp [Slist]

end A8A096017

theorem OMA.solution : OMA.R_oeis_a096017_R1.H3 := A8A096017.h3
