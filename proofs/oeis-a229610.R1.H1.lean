import OMAReductions.R_oeis_a229610_R1
import Mathlib

namespace A7A229610

open OMA.S_oeis_a229610

theorem step_mono {a b : ℕ} (h : a ≤ b) : step a ≤ step b :=
  OMA.R_oeis_a229610_R1.step_upper (OMA.R_oeis_a229610_R1.step_mem b).1
    (by have := (OMA.R_oeis_a229610_R1.step_mem b).2; omega)

theorem step_lower {a c : ℕ} (h : ∀ n, 3 * a < n → n < c → ¬ n.Prime) : c ≤ step a := by
  by_contra hc
  push Not at hc
  obtain ⟨hp, hgt⟩ := OMA.R_oeis_a229610_R1.step_mem a
  exact h _ hgt hc hp

/-- Every number in `[n, b)` has a proper divisor taken in order from the list. -/
def cert (n b : ℕ) : List ℕ → Bool
  | [] => Nat.beq n b
  | d :: ds => Nat.blt 1 d && Nat.blt d n && Nat.beq (n % d) 0 && cert (n + 1) b ds

theorem cert_sound : ∀ (ds : List ℕ) (n b : ℕ), cert n b ds = true →
    ∀ m, n ≤ m → m < b → ¬ m.Prime
  | [], n, b, h, m, h1, h2 => by
    simp only [cert, Nat.beq_eq] at h
    omega
  | d :: ds, n, b, h, m, h1, h2 => by
    simp only [cert, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨hd1, hdn⟩, hmod⟩, hrest⟩ := h
    by_cases hm : m = n
    · rw [hm]
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hd1 hdn
    · exact cert_sound ds (n + 1) b hrest m (by omega) h2

/-- Consecutive entries `a, b` of the list satisfy: no prime in `(3a, b)`. -/
def chainOK : List ℕ → List (List ℕ) → Bool
  | [_], [] => true
  | a :: b :: rest, ds :: dss => cert (3 * a + 1) b ds && chainOK (b :: rest) dss
  | _, _ => false

theorem chain_sound : ∀ (l : List ℕ) (a s : ℕ) (dss : List (List ℕ)),
    chainOK (a :: l) dss = true → a ≤ s →
    (a :: l).getLast (List.cons_ne_nil a l) ≤ step^[l.length] s
  | [], a, s, dss, _, hs => by simpa using hs
  | b :: l, a, s, [], h, _ => by simp [chainOK] at h
  | b :: l, a, s, ds :: dss, h, hs => by
    simp only [chainOK, Bool.and_eq_true] at h
    have hb : b ≤ step s :=
      (step_lower (fun n h1 h2 => cert_sound ds (3 * a + 1) b h.1 n (by omega) h2)).trans
        (step_mono hs)
    have ih := chain_sound l b (step s) dss h.2 hb
    rw [List.getLast_cons (List.cons_ne_nil b l), List.length_cons, Function.iterate_succ_apply]
    exact ih

theorem iter_gt (s k : ℕ) : 3 * s < step^[k + 1] s := by
  induction k with
  | zero => exact (OMA.R_oeis_a229610_R1.step_mem s).2
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := (OMA.R_oeis_a229610_R1.step_mem (step^[k + 1] s)).2
    omega

theorem ne_iter {p s : ℕ} (h0 : p ≠ s) (h1 : p ≤ 3 * s) : ∀ k, p ≠ step^[k] s
  | 0 => h0
  | k + 1 => Nat.ne_of_lt (lt_of_le_of_lt h1 (iter_gt s k))

theorem ne_iter_succ {p s : ℕ} (h0 : p ≠ s) (h1 : ∀ k, p ≠ step^[k] (step s)) :
    ∀ k, p ≠ step^[k] s
  | 0 => h0
  | k + 1 => by rw [Function.iterate_succ_apply]; exact h1 k

theorem step2 : step 2 = 7 :=
  le_antisymm (OMA.R_oeis_a229610_R1.step_upper (by norm_num) (by norm_num))
    (step_lower (fun n h1 h2 => by omega))

theorem step3 : step 3 = 11 :=
  le_antisymm (OMA.R_oeis_a229610_R1.step_upper (by norm_num) (by norm_num))
    (step_lower (fun n h1 h2 => by
      have : n = 10 := by omega
      subst this
      norm_num))

theorem sInf_eq_of {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (hlow : ∀ p ∈ S, v ≤ p) : sInf S = v :=
  le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ hlow)

theorem starts1 : starts 1 = [2] := by
  show starts 0 ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts 0, ∀ k : ℕ, p ≠ step^[k] s}] = [2]
  rw [show starts 0 = [] from rfl]
  rw [sInf_eq_of (v := 2)]
  · rfl
  · exact ⟨Nat.prime_two, by simp⟩
  · exact fun p hp => hp.1.two_le

theorem starts2 : starts 2 = [2, 3] := by
  show starts 1 ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts 1, ∀ k : ℕ, p ≠ step^[k] s}] = [2, 3]
  rw [starts1]
  rw [sInf_eq_of (v := 3)]
  · rfl
  · refine ⟨Nat.prime_three, fun s hs => ?_⟩
    simp only [List.mem_singleton] at hs
    subst hs
    exact ne_iter (by decide) (by norm_num)
  · intro p hp
    by_contra hlt
    have h2 := hp.1.two_le
    have hp2 : p = 2 := by omega
    exact hp.2 2 (by simp) 0 (by simp [hp2])

theorem starts3 : starts 3 = [2, 3, 5] := by
  show starts 2 ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts 2, ∀ k : ℕ, p ≠ step^[k] s}] = [2, 3, 5]
  rw [starts2]
  rw [sInf_eq_of (v := 5)]
  · rfl
  · refine ⟨Nat.prime_five, fun s hs => ?_⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ne_iter (by decide) (by norm_num)
    · exact ne_iter (by decide) (by norm_num)
  · intro p hp
    by_contra hlt
    have h2 := hp.1.two_le
    have hp4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp.1 (by norm_num)
    rcases (show p = 2 ∨ p = 3 by omega) with h | h
    · exact hp.2 2 (by simp) 0 (by simp [h])
    · exact hp.2 3 (by simp) 0 (by simp [h])

theorem starts4 : starts 4 = [2, 3, 5, 13] := by
  show starts 3 ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts 3, ∀ k : ℕ, p ≠ step^[k] s}] =
    [2, 3, 5, 13]
  rw [starts3]
  rw [sInf_eq_of (v := 13)]
  · rfl
  · refine ⟨by norm_num, fun s hs => ?_⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ne_iter_succ (by decide) (by rw [step2]; exact ne_iter (by decide) (by norm_num))
    · exact ne_iter_succ (by decide) (by rw [step3]; exact ne_iter (by decide) (by norm_num))
    · exact ne_iter (by decide) (by norm_num)
  · intro p hp
    by_contra hlt
    have h2 := hp.1.two_le
    have hpr := hp.1
    interval_cases p
    · exact hp.2 2 (by simp) 0 rfl
    · exact hp.2 3 (by simp) 0 rfl
    · exact absurd hpr (by norm_num)
    · exact hp.2 5 (by simp) 0 rfl
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 1 (by rw [Function.iterate_one, step2])
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact hp.2 3 (by simp) 1 (by rw [Function.iterate_one, step3])
    · exact absurd hpr (by norm_num)

theorem start0 : start 0 = 2 := by unfold start; rw [starts1]; rfl
theorem start1 : start 1 = 3 := by unfold start; rw [starts2]; rfl
theorem start2 : start 2 = 5 := by unfold start; rw [starts3]; rfl
theorem start3 : start 3 = 13 := by unfold start; rw [starts4]; rfl

set_option maxRecDepth 100000 in
def row0 : List ℕ := [2,7,23,71,223,673,2027,6089,18269,54829,164503,493523,1480571,4441721,13325171,39975553,119926691,359780077,1079340313,3238020943,9714062893,29142188683,87426566057]

set_option maxRecDepth 100000 in
def cert0 : List (List ℕ) := [[],[2],[2],[2,5,2,7,2,3,2,13,2],[2,11,2],[2,43,2,7,2,3,2],[2,7,2,5,2,3,2],[2],[2,23,2,59,2,3,2,5,2,7,2,3,2,13,2,73,2,3,2,109,2],[2,13,2,103,2,3,2,5,2,271,2,3,2,179,2],[2,23,2,79,2,3,2,41,2,13,2,3,2],[2],[2,5,2,7,2,3,2],[2,5,2,79,2,3,2],[2,5,2,17,2,3,2,47,2,7,2,3,2,673,2,11,2,3,2,13,2,5,2,3,2,83,2,23,2,3,2,5,2,709,2,3,2,7,2],[2,79,2,73,2,3,2,7,2,23,2,3,2,149,2,5,2,3,2,4079,2,7,2,3,2,5,2,17,2,3,2],[2,5,2],[2,29921,2,5,2,3,2,19,2,7,2,3,2,5,2,12281,2,3,2,11,2,173,2,3,2,8039,2,73,2,3,2,27803,2,5,2,3,2,7,2,21991,2,3,2,5,2,19,2,3,2,227,2,7,2,3,2,1187,2,47,2,3,2,41,2,5,2,3,2,29,2,13,2,3,2,5,2,3323,2,3,2,7,2],[2,5639,2],[2,11,2,587,2,3,2,17,2,13,2,3,2,37,2,5,2,3,2,24593,2,3217,2,3,2,5,2,23,2,3,2,1063,2,277,2,3,2,487,2,7,2,3,2,19,2,5,2,3,2,8353,2,233,2,3,2,5,2,109,2,3,2,13,2],[2,17,2],[2,11,2,1861,2,3,2]]

set_option maxRecDepth 100000 in
def row1 : List ℕ := [3,11,37,113,347,1049,3163,9491,28477,85439,256337,769019,2307059,6921179,20763541,62290633,186871907,560615723,1681847191,5045541577,15136624739,45409874221,136229622677]

set_option maxRecDepth 100000 in
def cert1 : List (List ℕ) := [[2],[2,5,2],[2],[2,11,2,7,2,3,2],[2,7,2,5,2,3,2],[2,47,2,23,2,3,2,5,2,7,2,3,2,29,2],[2],[2,5,2],[2,37,2,5,2,3,2],[2,7,2,13,2,3,2,5,2,137,2,3,2,29,2,7,2,3,2],[2,7,2,5,2,3,2],[2],[2],[2,43,2],[2,5,2,7,2,3,2,13,2],[2,6553,2,12641,2,3,2],[2],[2,7451,2,37,2,3,2,83,2,17,2,3,2,41,2,5,2,3,2,11,2],[2,5,2],[2,29,2,5,2,3,2],[2,647,2],[2,5,2,31,2,3,2,157,2,8123,2,3,2]]

set_option maxRecDepth 100000 in
def row2 : List ℕ := [5,17,53,163,491,1481,4447,13367,40111,120349,361069,1083211,3249641,9748927,29246797,87740407,263221229,789663709,2368991137,7106973469,21320920421,63962761267,191888283869]

set_option maxRecDepth 100000 in
def cert2 : List (List ℕ) := [[2],[2],[2,7,2],[2],[2,5,2,7,2,3,2],[2,5,2],[2,11,2,5,2,3,2,7,2,13,2,3,2,5,2,19,2,3,2,31,2,7,2,3,2],[2,7,2,5,2,3,2,19,2],[2,5,2,7,2,3,2,13,2,17,2,3,2,151,2],[2,13,2,173,2,3,2,5,2,19,2,3,2,127,2,17,2,3,2,7,2],[2,19,2],[2,5,2,31,2,3,2],[2,5,2],[2,17,2,5,2,3,2,11,2,7,2,3,2,5,2],[2,13,2,5,2,3,2,29,2,7,2,3,2,5,2],[2,23,2,5,2,3,2],[2,109,2,179,2,3,2,5,2,79,2,3,2,28051,2,73,2,3,2,7,2],[2,2417,2,13,2,3,2,5,2],[2,19471,2,5,2,3,2,7,2,29,2,3,2,5,2,19,2,3,2,37,2,7,2,3,2,17,2,71713,2,3,2,59,2,5,2,3,2,12739,2,13711,2,3,2,5,2,16319,2,3,2,7,2,919,2,3,2,11,2],[2,41,2,7,2,3,2,5,2,367,2,3,2],[2,5,2],[2,23,2,5,2,3,2,31,2,7,2,3,2,5,2,29,2,3,2,13,2,5471,2,3,2,5903,2,11,2,3,2,1987,2,5,2,3,2,7,2,103,2,3,2,5,2,13,2,3,2,11,2,7,2,3,2,7121,2,19,2,3,2,127,2,5,2,3,2]]

set_option maxRecDepth 100000 in
def row3 : List ℕ := [13,41,127,383,1151,3457,10391,31177,93553,280673,842021,2526077,7578239,22734737,68204249,204612757,613838293,1841514887,5524544681,16573634053,49720902163,149162706499,447488119501]

set_option maxRecDepth 100000 in
def cert3 : List (List ℕ) := [[2],[2,5,2],[2],[2],[2,5,2],[2,11,2,5,2,3,2,97,2,7,2,3,2,5,2,13,2,3,2],[2,5,2],[2,11,2,5,2,3,2,89,2,7,2,3,2,5,2,139,2,3,2,17,2],[2,43,2,59,2,3,2,467,2,23,2,3,2],[2],[2,5,2,23,2,3,2,61,2,11,2,3,2],[2,13,2,5,2,3,2],[2,7,2,53,2,3,2,5,2,2281,2,3,2,227,2,7,2,3,2],[2,7,2,5,2,3,2,613,2,17,2,3,2,5,2,7,2,3,2,103,2,71,2,3,2,571,2,181,2,3,2,19,2,5,2,3,2],[2,11,2,7,2,3,2,5,2],[2,29,2,5,2,3,2,239,2,7,2,3,2,5,2,43,2,3,2,11,2],[2,15671,2,13,2,3,2],[2,11,2,5,2,3,2,7,2,19,2,3,2,5,2,5471,2,3,2],[2,5,2,137,2,3,2,13,2],[2,7,2],[2,4999,2,43,2,3,2,7,2],[2,31,2]]

theorem ok0 : chainOK row0 cert0 = true := by decide +kernel
theorem ok1 : chainOK row1 cert1 = true := by decide +kernel
theorem ok2 : chainOK row2 cert2 = true := by decide +kernel
theorem ok3 : chainOK row3 cert3 = true := by decide +kernel

theorem T0 : 87426566057 ≤ T 0 22 := by
  have h := chain_sound _ _ 2 _ ok0 le_rfl
  unfold T
  rw [start0]
  exact h

theorem T1 : 136229622677 ≤ T 1 22 := by
  have h := chain_sound _ _ 3 _ ok1 le_rfl
  unfold T
  rw [start1]
  exact h

theorem T2 : 191888283869 ≤ T 2 22 := by
  have h := chain_sound _ _ 5 _ ok2 le_rfl
  unfold T
  rw [start2]
  exact h

theorem T3 : 447488119501 ≤ T 3 22 := by
  have h := chain_sound _ _ 13 _ ok3 le_rfl
  unfold T
  rw [start3]
  exact h

end A7A229610

open OMA.S_oeis_a229610 in
theorem OMA.solution : OMA.R_oeis_a229610_R1.H1 := by
  intro i
  match i with
  | ⟨0, _⟩ =>
    show (0.928655 : ℝ) ≤ (T 0 22 : ℝ) / 3 ^ 23
    have h : ((87426566057 : ℕ) : ℝ) ≤ (T 0 22 : ℝ) := by exact_mod_cast A7A229610.T0
    calc (0.928655 : ℝ) ≤ ((87426566057 : ℕ) : ℝ) / 3 ^ 23 := by norm_num
      _ ≤ (T 0 22 : ℝ) / 3 ^ 23 := by gcongr
  | ⟨1, _⟩ =>
    show (1.447047 : ℝ) ≤ (T 1 22 : ℝ) / 3 ^ 23
    have h : ((136229622677 : ℕ) : ℝ) ≤ (T 1 22 : ℝ) := by exact_mod_cast A7A229610.T1
    calc (1.447047 : ℝ) ≤ ((136229622677 : ℕ) : ℝ) / 3 ^ 23 := by norm_num
      _ ≤ (T 1 22 : ℝ) / 3 ^ 23 := by gcongr
  | ⟨2, _⟩ =>
    show (2.038260 : ℝ) ≤ (T 2 22 : ℝ) / 3 ^ 23
    have h : ((191888283869 : ℕ) : ℝ) ≤ (T 2 22 : ℝ) := by exact_mod_cast A7A229610.T2
    calc (2.038260 : ℝ) ≤ ((191888283869 : ℕ) : ℝ) / 3 ^ 23 := by norm_num
      _ ≤ (T 2 22 : ℝ) / 3 ^ 23 := by gcongr
  | ⟨3, _⟩ =>
    show (4.753271 : ℝ) ≤ (T 3 22 : ℝ) / 3 ^ 23
    have h : ((447488119501 : ℕ) : ℝ) ≤ (T 3 22 : ℝ) := by exact_mod_cast A7A229610.T3
    calc (4.753271 : ℝ) ≤ ((447488119501 : ℕ) : ℝ) / 3 ^ 23 := by norm_num
      _ ≤ (T 3 22 : ℝ) / 3 ^ 23 := by gcongr
