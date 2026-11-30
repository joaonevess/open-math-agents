import OMAReductions.R_oeis_a229607_R1
import Mathlib

namespace A7A229607

open OMA.S_oeis_a229607

theorem step_mono {a b : ℕ} (h : a ≤ b) : step a ≤ step b :=
  Nat.findGreatest_mono_right _ (by omega)

/-- `step a ≤ b` as soon as no prime lies in `(b, 2a - 1]`. -/
theorem step_upper {a b : ℕ} (h : ∀ n, b < n → n < 2 * a → ¬ n.Prime) : step a ≤ b := by
  by_contra hc
  push Not at hc
  have hle : step a ≤ 2 * a - 1 := Nat.findGreatest_le _
  have hp : (step a).Prime := Nat.findGreatest_of_ne_zero rfl (by omega)
  exact h _ hc (by omega) hp

theorem step_ge {a q : ℕ} (hq : q.Prime) (h : q ≤ 2 * a - 1) : q ≤ step a :=
  Nat.le_findGreatest h hq

/-- Bertrand: `step p > p` for `p ≥ 2`. -/
theorem step_gt {p : ℕ} (hp : 2 ≤ p) : p < step p := by
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hne : q ≠ 2 * p := by
    intro h
    rw [h] at hq
    exact Nat.not_prime_mul (by norm_num) (by omega) hq
  exact lt_of_lt_of_le h1 (step_ge hq (by omega))

theorem iter_ge {s : ℕ} (hs : 2 ≤ s) : ∀ k, s ≤ step^[k] s
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have := iter_ge hs k
    exact (this.trans (step_gt (by omega)).le)

theorem ne_iter_lt {p s : ℕ} (hs : 2 ≤ s) (h : p < s) : ∀ k, p ≠ step^[k] s :=
  fun k => Nat.ne_of_lt (lt_of_lt_of_le h (iter_ge hs k))

theorem ne_iter_succ {p s : ℕ} (h0 : p ≠ s) (h1 : ∀ k, p ≠ step^[k] (step s)) :
    ∀ k, p ≠ step^[k] s
  | 0 => h0
  | k + 1 => by rw [Function.iterate_succ_apply]; exact h1 k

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

/-- Consecutive entries `a, b`: no prime in `(b, 2a - 1]`. -/
def chainOK : List ℕ → List (List ℕ) → Bool
  | [_], [] => true
  | a :: b :: rest, ds :: dss => cert (b + 1) (2 * a) ds && chainOK (b :: rest) dss
  | _, _ => false

theorem chain_sound : ∀ (l : List ℕ) (a s : ℕ) (dss : List (List ℕ)),
    chainOK (a :: l) dss = true → s ≤ a →
    step^[l.length] s ≤ (a :: l).getLast (List.cons_ne_nil a l)
  | [], a, s, dss, _, hs => by simpa using hs
  | b :: l, a, s, [], h, _ => by simp [chainOK] at h
  | b :: l, a, s, ds :: dss, h, hs => by
    simp only [chainOK, Bool.and_eq_true] at h
    have hb : step s ≤ b :=
      (step_mono hs).trans
        (step_upper (fun n h1 h2 => cert_sound ds (b + 1) (2 * a) h.1 n (by omega) h2))
    have ih := chain_sound l b (step s) dss h.2 hb
    rw [List.getLast_cons (List.cons_ne_nil b l), List.length_cons, Function.iterate_succ_apply]
    exact ih

theorem step_exact {a q : ℕ} (hq : q.Prime) (hle : q ≤ 2 * a - 1)
    (h : ∀ n, q < n → n < 2 * a → ¬ n.Prime) : step a = q :=
  le_antisymm (step_upper h) (step_ge hq hle)

theorem s2 : step 2 = 3 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by omega)
theorem s3 : step 3 = 5 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by omega)
theorem s5 : step 5 = 7 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by
  interval_cases n <;> norm_num)
theorem s7 : step 7 = 13 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by omega)
theorem s13 : step 13 = 23 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by
  interval_cases n <;> norm_num)
theorem s23 : step 23 = 43 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by
  interval_cases n <;> norm_num)
theorem s11 : step 11 = 19 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by
  interval_cases n <;> norm_num)
theorem s19 : step 19 = 37 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by
  interval_cases n <;> norm_num)
theorem s17 : step 17 = 31 := step_exact (by norm_num) (by norm_num) (fun n h1 h2 => by
  interval_cases n <;> norm_num)

theorem sInf_eq_of {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (hlow : ∀ p ∈ S, v ≤ p) : sInf S = v :=
  le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ hlow)

/-- Row of `2`: `2, 3, 5, 7, 13, 23, 43, ...`. -/
theorem row2_ne_of {p : ℕ} (h : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 13 ∧ p ≠ 23)
    (hlt : p < 43) : ∀ k, p ≠ step^[k] 2 := by
  refine ne_iter_succ h.1 ?_
  rw [s2]
  refine ne_iter_succ h.2.1 ?_
  rw [s3]
  refine ne_iter_succ h.2.2.1 ?_
  rw [s5]
  refine ne_iter_succ h.2.2.2.1 ?_
  rw [s7]
  refine ne_iter_succ h.2.2.2.2.1 ?_
  rw [s13]
  refine ne_iter_succ h.2.2.2.2.2 ?_
  rw [s23]
  exact ne_iter_lt (by norm_num) hlt

/-- Row of `11`: `11, 19, 37, ...`. -/
theorem row11_ne_of {p : ℕ} (h : p ≠ 11 ∧ p ≠ 19) (hlt : p < 37) : ∀ k, p ≠ step^[k] 11 :=
  ne_iter_succ h.1 (by rw [s11]; exact ne_iter_succ h.2 (by rw [s19]; exact ne_iter_lt (by norm_num) hlt))

/-- Row of `17`: `17, 31, ...`. -/
theorem row17_ne_of {p : ℕ} (h : p ≠ 17) (hlt : p < 31) : ∀ k, p ≠ step^[k] 17 :=
  ne_iter_succ h (by rw [s17]; exact ne_iter_lt (by norm_num) hlt)

theorem starts1 : starts 1 = [2] := by
  show starts 0 ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts 0, ∀ k : ℕ, p ≠ step^[k] s}] = [2]
  rw [show starts 0 = [] from rfl]
  rw [sInf_eq_of (v := 2)]
  · rfl
  · exact ⟨Nat.prime_two, by simp⟩
  · exact fun p hp => hp.1.two_le

theorem starts2 : starts 2 = [2, 11] := by
  show starts 1 ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts 1, ∀ k : ℕ, p ≠ step^[k] s}] = [2, 11]
  rw [starts1]
  rw [sInf_eq_of (v := 11)]
  · rfl
  · refine ⟨by norm_num, fun s hs => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact row2_ne_of (by decide) (by norm_num)
  · intro p hp
    by_contra hlt
    have h2 := hp.1.two_le
    have hpr := hp.1
    interval_cases p
    · exact hp.2 2 (by simp) 0 rfl
    · exact hp.2 2 (by simp) 1 (by rw [Function.iterate_one, s2])
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 2 (by show 5 = step (step 2); rw [s2, s3])
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 3 (by show 7 = step (step (step 2)); rw [s2, s3, s5])
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)

theorem starts3 : starts 3 = [2, 11, 17] := by
  show starts 2 ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts 2, ∀ k : ℕ, p ≠ step^[k] s}] =
    [2, 11, 17]
  rw [starts2]
  rw [sInf_eq_of (v := 17)]
  · rfl
  · refine ⟨by norm_num, fun s hs => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact row2_ne_of (by decide) (by norm_num)
    · exact row11_ne_of (by decide) (by norm_num)
  · intro p hp
    by_contra hlt
    have h2 := hp.1.two_le
    have hpr := hp.1
    interval_cases p
    · exact hp.2 2 (by simp) 0 rfl
    · exact hp.2 2 (by simp) 1 (by rw [Function.iterate_one, s2])
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 2 (by show 5 = step (step 2); rw [s2, s3])
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 3 (by show 7 = step (step (step 2)); rw [s2, s3, s5])
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact hp.2 11 (by simp) 0 rfl
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 4 (by show 13 = step (step (step (step 2))); rw [s2, s3, s5, s7])
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)

theorem starts4 : starts 4 = [2, 11, 17, 29] := by
  show starts 3 ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts 3, ∀ k : ℕ, p ≠ step^[k] s}] =
    [2, 11, 17, 29]
  rw [starts3]
  rw [sInf_eq_of (v := 29)]
  · rfl
  · refine ⟨by norm_num, fun s hs => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact row2_ne_of (by decide) (by norm_num)
    · exact row11_ne_of (by decide) (by norm_num)
    · exact row17_ne_of (by decide) (by norm_num)
  · intro p hp
    by_contra hlt
    have h2 := hp.1.two_le
    have hpr := hp.1
    interval_cases p
    · exact hp.2 2 (by simp) 0 rfl
    · exact hp.2 2 (by simp) 1 (by rw [Function.iterate_one, s2])
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 2 (by show 5 = step (step 2); rw [s2, s3])
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 3 (by show 7 = step (step (step 2)); rw [s2, s3, s5])
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact hp.2 11 (by simp) 0 rfl
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 4 (by show 13 = step (step (step (step 2))); rw [s2, s3, s5, s7])
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact hp.2 17 (by simp) 0 rfl
    · exact absurd hpr (by norm_num)
    · exact hp.2 11 (by simp) 1 (by rw [Function.iterate_one, s11])
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact hp.2 2 (by simp) 5
        (by show 23 = step (step (step (step (step 2)))); rw [s2, s3, s5, s7, s13])
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)
    · exact absurd hpr (by norm_num)

theorem start0 : start 0 = 2 := by unfold start; rw [starts1]; rfl
theorem start1 : start 1 = 11 := by unfold start; rw [starts2]; rfl
theorem start2 : start 2 = 17 := by unfold start; rw [starts3]; rfl
theorem start3 : start 3 = 29 := by unfold start; rw [starts4]; rfl

set_option maxRecDepth 100000 in
def row0 : List ℕ := [2,3,5,7,13,23,43,83,163,317,631,1259,2503,5003,9973,19937,39869,79699,159389,318751,637499,1274989,2549951,5099893,10199767,20399531,40799041,81598067,163196129,326392249,652784471,1305568919,2611137817,5222275627,10444551233,20889102457,41778204911]

set_option maxRecDepth 100000 in
def cert0 : List (List ℕ) := [[],[],[2,3],[],[2,5],[2,3],[2,5],[2,3],[2,11,2,3,2,17,2,5],[2,3],[2,13],[2,3,2,23,2,13,2,3,2,7,2,5,2,3],[2,5],[2,3,2,11,2,17,2,3,2,67,2,5,2,3,2,7,2,97,2,3,2,5,2,13,2,3,2,73,2,7,2,3],[2,127,2,3,2,7,2,5],[2,13,2,3],[2,3,2,13,2,5,2,3,2,7,2,79,2,3,2,5,2,11,2,3,2,29,2,7,2,3,2,61,2,13,2,3,2,71,2,5,2,3],[2,19,2,3,2,5,2,7],[2,3,2,5,2,23,2,3,2,151,2,19,2,3,2,17,2,11,2,3,2,7,2,5,2,3],[2,769],[2,3,2,43,2,5,2,3],[2,7,2,3,2,1307,2,401,2,3,2,13,2,5,2,3,2,1093,2,19,2,3,2,5,2,359],[2,3,2,11,2,7,2,3],[2,3,2,2887,2,571,2,3,2,7,2,17,2,3,2,11,2,5],[2,7],[2,3,2,5,2,67,2,3,2,101,2,277,2,3,2,13,2,7,2,3],[2,7,2,3,2,79,2,5,2,3,2,17,2,157],[2,7,2,3],[2,3,2,11,2,5,2,3],[2,11,2,3,2,2141,2,17,2,3,2,13,2,5,2,3,2,7,2,157,2,3,2,5,2,283],[2,5477,2,3,2,5,2,13,2,3,2,79,2,59,2,3,2,31,2,37,2,3],[2,3,2,34141,2,7,2,3,2,1747,2,8839,2,3,2,19,2,5,2,3],[2,3,2,6491,2,3851],[2,5,2,3,2,17,2,113,2,3,2,5,2,13,2,3,2,42743,2,37],[2,3,2,17,2,90821,2,3],[2,149]]

set_option maxRecDepth 100000 in
def row1 : List ℕ := [11,19,37,73,139,277,547,1093,2179,4357,8713,17419,34819,69623,139241,278479,556957,1113899,2227789,4455569,8911103,17822183,35644363,71288717,142577423,285154817,570309617,1140619231,2281238461,4562476909,9124953811,18249907619,36499815229,72999630437,145999260863,291998521691,583997043373]

set_option maxRecDepth 100000 in
def cert1 : List (List ℕ) := [[2,3],[],[],[2,3,2,11,2,5],[],[2,3,2,19,2,7],[],[2,3,2,37,2,5],[],[],[2,3,2,7,2,5],[2,3,2,97,2,5,2,3,2,29,2,61,2,3,2,5,2,11],[2,5,2,3,2,7,2,179,2,3,2,5,2,83],[2,13,2,3],[2,3],[],[2,53,2,3,2,5,2,73,2,3,2,1021,2,19],[2,3,2,769,2,5,2,3],[2,499,2,3,2,5,2,7],[2,5,2,3,2,569,2,11,2,3,2,5,2,37,2,3,2,79,2,13,2,3,2,367,2,83,2,3,2,7,2,5,2,3],[2,5,2,3,2,7,2,241,2,3,2,5,2,37,2,3,2,67,2,7,2,3],[2,3],[2,179,2,3,2,11,2,5],[2,5,2,3,2,7537,2,173,2,3],[2,37,2,3,2,5987,2,5,2,3,2,1409,2,13,2,3,2,5,2,11,2,3,2,12109,2,89,2,3],[2,11,2,3,2,13,2,5,2,3,2,127,2,41,2,3],[2,3],[],[2,3,2,4127,2,5,2,3,2,7,2,1229],[2,3,2,5,2,7],[2,11],[2,3,2,7,2,5,2,3],[2,71,2,3,2,157,2,5,2,3,2,67139,2,11,2,3,2,5,2,13],[2,5,2,3,2,7,2,1399,2,3],[2,17,2,3,2,67,2,2143,2,3,2,7,2,5,2,3,2,457,2,13,2,3,2,5,2,7,2,3,2,11027,2,23,2,3],[2,3,2,11,2,23473,2,3]]

set_option maxRecDepth 100000 in
def row2 : List ℕ := [17,31,61,113,223,443,883,1759,3517,7027,14051,28099,56197,112363,224717,449419,898823,1797641,3595271,7190537,14381041,28762081,57524111,115048217,230096423,460192829,920385623,1840771223,3681542443,7363084867,14726169707,29452339409,58904678813,117809357593,235618715179,471237430351,942474860693]

set_option maxRecDepth 100000 in
def cert2 : List (List ℕ) := [[2,3],[],[2,5,2,3,2,7,2,11],[2,3],[2,5],[2,3],[2,3,2,41,2,5],[],[2,3,2,79,2,13],[2,13],[2,3],[],[2,3,2,313,2,37,2,3,2,103,2,5,2,3,2,109,2,41,2,3,2,5,2,11,2,3,2,167,2,71],[2,11,2,3,2,17,2,5],[2,3,2,13,2,5,2,3,2,17,2,79,2,3],[2,5,2,3,2,43,2,251,2,3,2,5,2,907],[2,173,2,3],[2,11,2,3,2,7,2,17,2,3],[2,41,2,3],[2,3,2,5,2,223,2,3,2,1171,2,1627,2,3,2,1319,2,7,2,3,2,401,2,5,2,3,2,769,2,29,2,3],[],[2,229,2,3,2,7,2,113,2,3,2,67,2,5,2,3,2,13,2,7,2,3,2,5,2,11,2,3,2,17,2,4049,2,3,2,1933,2,263,2,3,2,19,2,5,2,3,2,7,2,103],[2,11,2,3],[2,5,2,3,2,1109,2,181,2,3],[2,7,2,3,2,5,2,13,2,3,2,1039,2,11,2,3],[2,5,2,3,2,31,2,11,2,3,2,5,2,127,2,3,2,7,2,191,2,3,2,271,2,103,2,3,2,11,2,5,2,3],[2,5,2,3,2,11,2,13,2,3,2,5,2,17,2,3,2,13217,2,19,2,3],[2,3],[2,3,2,8753,2,149,2,3,2,19,2,617,2,3,2,7,2,5],[2,17,2,3,2,139,2,5,2,3,2,37,2,337,2,3,2,5,2,23,2,3,2,7,2,11],[2,11,2,3],[2,5,2,3],[2,3,2,214021,2,127,2,3,2,7,2,5,2,3,2,23,2,11,2,3,2,5,2,7,2,3,2,17,2,281,2,3],[2,3,2,83,2,5],[2,3,2,5,2,27487],[2,5,2,3,2,115693,2,11]]

set_option maxRecDepth 100000 in
def row3 : List ℕ := [29,53,103,199,397,787,1571,3137,6271,12541,25073,50131,100237,200467,400931,801859,1603711,3207397,6414787,12829573,25659107,51318209,102636403,205272803,410545549,821091083,1642182151,3284364271,6568728541,13137457079,26274914143,52549828271,105099656539,210199313069,420398626129,840797252159,1681594504267]

set_option maxRecDepth 100000 in
def cert3 : List (List ℕ) := [[2,5,2,3],[2,3],[2,3,2,7,2,5],[],[2,3,2,7,2,13],[2,11],[2,43,2,3],[2,3],[],[2,5,2,3,2,31,2,7],[2,3,2,5,2,181,2,3,2,7,2,41,2,3],[2,3,2,59,2,11,2,3,2,7,2,17,2,3,2,29,2,5,2,3,2,107,2,7],[2,3,2,307,2,7],[2,13],[2,3],[2,3,2,5,2,109],[2,3,2,53,2,1061,2,3,2,7,2,19,2,3,2,11,2,5,2,3,2,23,2,7],[2,3,2,1999,2,7],[],[2,7,2,3,2,29,2,5,2,3,2,97,2,79,2,3,2,5,2,13,2,3,2,191,2,47,2,3,2,7,2,11,2,3,2,1571,2,5],[2,7,2,3],[2,3,2,41,2,37,2,3,2,11,2,5,2,3],[2,5],[2,3,2,11,2,5,2,3,2,19,2,23,2,3,2,5,2,4273,2,3,2,137,2,13831,2,3,2,13,2,53,2,3,2,7,2,5,2,3,2,331,2,1489,2,3,2,5,2,7,2,3,2,1013,2,13,2,3],[2,5,2,3,2,7,2,8779,2,3,2,5,2,67],[2,3,2,5,2,7,2,3,2,97,2,157,2,3],[2,3,2,5,2,47,2,3,2,11,2,17,2,3,2,15823,2,29,2,3,2,7,2,5,2,3,2,4871,2,19],[],[2,7],[2,3,2,383,2,11,2,3,2,25799,2,5,2,3],[2,17,2,3,2,1277,2,13,2,3,2,181,2,5],[2,3],[2,11,2,3,2,5,2,13],[2,3,2,17,2,5,2,3],[2,593,2,3,2,5,2,43,2,3,2,61,2,41,2,3,2,780323,2,2207,2,3,2,7,2,5,2,3,2,947,2,13,2,3,2,5,2,7,2,3,2,263,2,48541,2,3,2,11,2,160879,2,3,2,29,2,5,2,3,2,3457,2,19,2,3,2,5,2,157,2,3,2,109,2,23,2,3,2,621937,2,7,2,3,2,13,2,5,2,3,2,17,2,11,2,3,2,5,2,37],[2,3,2,11,2,99149,2,3,2,17,2,31,2,3,2,1213,2,5,2,3,2,7,2,13,2,3,2,5,2,89,2,3,2,11621,2,7,2,3,2,1045507,2,19,2,3,2,52807,2,5,2,3]]

theorem ok0 : chainOK row0 cert0 = true := by decide +kernel
theorem ok1 : chainOK row1 cert1 = true := by decide +kernel
theorem ok2 : chainOK row2 cert2 = true := by decide +kernel
theorem ok3 : chainOK row3 cert3 = true := by decide +kernel

theorem T0 : T 0 36 ≤ 41778204911 := by
  have h := chain_sound _ _ 2 _ ok0 le_rfl
  unfold T
  rw [start0]
  exact h

theorem T1 : T 1 36 ≤ 583997043373 := by
  have h := chain_sound _ _ 11 _ ok1 le_rfl
  unfold T
  rw [start1]
  exact h

theorem T2 : T 2 36 ≤ 942474860693 := by
  have h := chain_sound _ _ 17 _ ok2 le_rfl
  unfold T
  rw [start2]
  exact h

theorem T3 : T 3 36 ≤ 1681594504267 := by
  have h := chain_sound _ _ 29 _ ok3 le_rfl
  unfold T
  rw [start3]
  exact h

end A7A229607

open OMA.S_oeis_a229607 in
theorem OMA.solution : OMA.R_oeis_a229607_R1.H2 := by
  intro i
  match i with
  | ⟨0, _⟩ =>
    show (T 0 36 : ℝ) / 2 ^ 37 < (0.303977 : ℝ)
    have h : (T 0 36 : ℝ) ≤ ((41778204911 : ℕ) : ℝ) := by exact_mod_cast A7A229607.T0
    calc (T 0 36 : ℝ) / 2 ^ 37 ≤ ((41778204911 : ℕ) : ℝ) / 2 ^ 37 := by gcongr
      _ < 0.303977 := by norm_num
  | ⟨1, _⟩ =>
    show (T 1 36 : ℝ) / 2 ^ 37 < (4.249138 : ℝ)
    have h : (T 1 36 : ℝ) ≤ ((583997043373 : ℕ) : ℝ) := by exact_mod_cast A7A229607.T1
    calc (T 1 36 : ℝ) / 2 ^ 37 ≤ ((583997043373 : ℕ) : ℝ) / 2 ^ 37 := by gcongr
      _ < 4.249138 := by norm_num
  | ⟨2, _⟩ =>
    show (T 2 36 : ℝ) / 2 ^ 37 < (6.857408 : ℝ)
    have h : (T 2 36 : ℝ) ≤ ((942474860693 : ℕ) : ℝ) := by exact_mod_cast A7A229607.T2
    calc (T 2 36 : ℝ) / 2 ^ 37 ≤ ((942474860693 : ℕ) : ℝ) / 2 ^ 37 := by gcongr
      _ < 6.857408 := by norm_num
  | ⟨3, _⟩ =>
    show (T 3 36 : ℝ) / 2 ^ 37 < (12.235211 : ℝ)
    have h : (T 3 36 : ℝ) ≤ ((1681594504267 : ℕ) : ℝ) := by exact_mod_cast A7A229607.T3
    calc (T 3 36 : ℝ) / 2 ^ 37 ≤ ((1681594504267 : ℕ) : ℝ) / 2 ^ 37 := by gcongr
      _ < 12.235211 := by norm_num
