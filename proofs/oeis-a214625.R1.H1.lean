import OMAReductions.R_oeis_a214625_R1

namespace A9A214625

open OMA.S_oeis_a214625

def pc (e : ℕ) : ℕ := (Nat.digits 2 e).sum

theorem fd_one : fdCount 1 = 0 := by
  simp [fdCount]

theorem fd_prime_pow (p e : ℕ) (hp : p.Prime) (he : 0 < e) : fdCount (p ^ e) = pc e := by
  unfold fdCount pc
  rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.sum_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

theorem fd_mul (a b : ℕ) (hab : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    fdCount (a * b) = fdCount a + fdCount b := by
  unfold fdCount
  rw [Nat.primeFactors_mul ha hb, Finset.sum_union hab.disjoint_primeFactors,
    Nat.factorization_mul ha hb]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hpb : b.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hq : p ∈ b.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hd, hb⟩
      exact Finset.disjoint_left.mp hab.disjoint_primeFactors hp hq
    simp [hpb]
  · apply Finset.sum_congr rfl
    intro p hp
    have hpa : a.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hq : p ∈ a.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hd, ha⟩
      exact Finset.disjoint_left.mp hab.disjoint_primeFactors hq hp
    simp [hpa]

def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || p % d != 0)

theorem prime_of_primeB (p : ℕ) (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmp hdvd => ?_⟩
  rcases h.2 m hmp with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

def certOk : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (p, e) :: rest, lo => decide (lo < p) && primeB p && decide (0 < e) && certOk rest p

def cprod : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * cprod rest

def csum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, e) :: rest => pc e + csum rest

theorem cert_spec : ∀ (c : List (ℕ × ℕ)) (lo : ℕ), certOk c lo = true →
    cprod c ≠ 0 ∧ fdCount (cprod c) = csum c ∧ ∀ q, q.Prime → q ∣ cprod c → lo < q := by
  intro c
  induction c with
  | nil =>
    intro lo _
    refine ⟨by simp [cprod], by simp [cprod, csum, fd_one], ?_⟩
    intro q hq hd
    simp only [cprod, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons pe rest ih =>
    intro lo h
    obtain ⟨p, e⟩ := pe
    simp only [certOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlo, hpB⟩, he⟩, hrest⟩ := h
    have hp := prime_of_primeB p hpB
    obtain ⟨h0, hfd, hdv⟩ := ih p hrest
    have hndvd : ¬ p ∣ cprod rest := fun hd => (lt_irrefl p) (hdv p hp hd)
    have hcop : Nat.Coprime (p ^ e) (cprod rest) :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd)
    have hpe : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
    refine ⟨?_, ?_, ?_⟩
    · simp only [cprod]
      exact mul_ne_zero hpe h0
    · simp only [cprod, csum]
      rw [fd_mul _ _ hcop hpe h0, fd_prime_pow p e hp he, hfd]
    · intro q hq hd
      simp only [cprod] at hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
        omega
      · have := hdv q hq h1
        omega

set_option maxRecDepth 100000 in
def tbl : List (ℕ × List (ℕ × ℕ)) := [(2, [(2, 1)]),
  (3, [(3, 1)]),
  (4, [(2, 2)]),
  (5, [(5, 1)]),
  (6, [(2, 1), (3, 1)]),
  (7, [(7, 1)]),
  (8, [(2, 3)]),
  (9, [(3, 2)]),
  (10, [(2, 1), (5, 1)]),
  (11, [(11, 1)]),
  (12, [(2, 2), (3, 1)]),
  (13, [(13, 1)]),
  (14, [(2, 1), (7, 1)]),
  (15, [(3, 1), (5, 1)]),
  (16, [(2, 4)]),
  (17, [(17, 1)]),
  (18, [(2, 1), (3, 2)]),
  (19, [(19, 1)]),
  (20, [(2, 2), (5, 1)]),
  (21, [(3, 1), (7, 1)]),
  (22, [(2, 1), (11, 1)]),
  (23, [(23, 1)]),
  (24, [(2, 3), (3, 1)]),
  (25, [(5, 2)]),
  (26, [(2, 1), (13, 1)]),
  (27, [(3, 3)]),
  (28, [(2, 2), (7, 1)]),
  (29, [(29, 1)]),
  (30, [(2, 1), (3, 1), (5, 1)]),
  (31, [(31, 1)]),
  (32, [(2, 5)]),
  (33, [(3, 1), (11, 1)]),
  (34, [(2, 1), (17, 1)]),
  (35, [(5, 1), (7, 1)]),
  (36, [(2, 2), (3, 2)]),
  (37, [(37, 1)]),
  (38, [(2, 1), (19, 1)]),
  (39, [(3, 1), (13, 1)]),
  (40, [(2, 3), (5, 1)]),
  (41, [(41, 1)]),
  (42, [(2, 1), (3, 1), (7, 1)]),
  (43, [(43, 1)]),
  (44, [(2, 2), (11, 1)]),
  (45, [(3, 2), (5, 1)]),
  (46, [(2, 1), (23, 1)]),
  (47, [(47, 1)]),
  (48, [(2, 4), (3, 1)]),
  (49, [(7, 2)]),
  (50, [(2, 1), (5, 2)]),
  (51, [(3, 1), (17, 1)]),
  (52, [(2, 2), (13, 1)]),
  (53, [(53, 1)]),
  (54, [(2, 1), (3, 3)]),
  (55, [(5, 1), (11, 1)]),
  (56, [(2, 3), (7, 1)]),
  (57, [(3, 1), (19, 1)]),
  (58, [(2, 1), (29, 1)]),
  (59, [(59, 1)]),
  (60, [(2, 2), (3, 1), (5, 1)]),
  (61, [(61, 1)]),
  (62, [(2, 1), (31, 1)]),
  (63, [(3, 2), (7, 1)]),
  (64, [(2, 6)]),
  (65, [(5, 1), (13, 1)]),
  (66, [(2, 1), (3, 1), (11, 1)]),
  (67, [(67, 1)]),
  (68, [(2, 2), (17, 1)]),
  (69, [(3, 1), (23, 1)]),
  (70, [(2, 1), (5, 1), (7, 1)]),
  (71, [(71, 1)]),
  (72, [(2, 3), (3, 2)]),
  (73, [(73, 1)]),
  (74, [(2, 1), (37, 1)]),
  (75, [(3, 1), (5, 2)]),
  (76, [(2, 2), (19, 1)]),
  (77, [(7, 1), (11, 1)]),
  (78, [(2, 1), (3, 1), (13, 1)]),
  (79, [(79, 1)]),
  (80, [(2, 4), (5, 1)]),
  (81, [(3, 4)]),
  (82, [(2, 1), (41, 1)]),
  (83, [(83, 1)]),
  (84, [(2, 2), (3, 1), (7, 1)]),
  (85, [(5, 1), (17, 1)]),
  (86, [(2, 1), (43, 1)]),
  (87, [(3, 1), (29, 1)]),
  (88, [(2, 3), (11, 1)]),
  (89, [(89, 1)]),
  (90, [(2, 1), (3, 2), (5, 1)]),
  (91, [(7, 1), (13, 1)]),
  (92, [(2, 2), (23, 1)]),
  (93, [(3, 1), (31, 1)]),
  (94, [(2, 1), (47, 1)]),
  (95, [(5, 1), (19, 1)]),
  (96, [(2, 5), (3, 1)]),
  (97, [(97, 1)]),
  (98, [(2, 1), (7, 2)]),
  (99, [(3, 2), (11, 1)]),
  (100, [(2, 2), (5, 2)]),
  (101, [(101, 1)])]

def fdTab (x : ℕ) : ℕ :=
  match tbl.lookup x with
  | some c => csum c
  | none => 0

def tblOk (x : ℕ) : Bool :=
  match tbl.lookup x with
  | some c => cprod c == x && certOk c 0
  | none => false

set_option maxRecDepth 100000 in
theorem tblOk_all : (List.range' 2 100).all tblOk = true := by decide +kernel

theorem fd_eq (x : ℕ) (h2 : 2 ≤ x) (h101 : x ≤ 101) : fdCount x = fdTab x := by
  have hx : tblOk x = true := by
    have := List.all_eq_true.mp tblOk_all x (by rw [List.mem_range']; refine ⟨x - 2, by omega, by omega⟩)
    exact this
  unfold tblOk at hx
  unfold fdTab
  split at hx
  · next c hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨hprod, hok⟩ := hx
    have := (cert_spec c 0 hok).2.1
    rw [hprod] at this
    exact this
  · exact absurd hx (by simp)

def reach : ℕ → ℕ → Bool
  | x, 0 => fdTab x == 1
  | x, f + 1 => fdTab x == 1 ||
      (decide (2 ≤ x + fdTab x - 1) && decide (x + fdTab x - 1 ≤ 101) && reach (x + fdTab x - 1) f)

theorem reach_spec : ∀ f x, reach x f = true → 2 ≤ x → x ≤ 101 →
    ∃ i, fdCount (g^[i] x) = 1 := by
  intro f
  induction f with
  | zero =>
    intro x h h2 h101
    simp only [reach, beq_iff_eq] at h
    exact ⟨0, by simp [fd_eq x h2 h101, h]⟩
  | succ f ih =>
    intro x h h2 h101
    simp only [reach, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨hl, hu⟩, hr⟩
    · exact ⟨0, by simp [fd_eq x h2 h101, h]⟩
    · obtain ⟨i, hi⟩ := ih _ hr hl hu
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have hg : g x = x + fdTab x - 1 := by
        unfold g
        rw [fd_eq x h2 h101]
      rw [hg]
      exact hi

set_option maxRecDepth 100000 in
theorem reach_all : (List.range' 2 99).all (fun n => reach n 20) = true := by decide +kernel

end A9A214625

theorem OMA.solution : OMA.R_oeis_a214625_R1.H1 := by
  unfold OMA.R_oeis_a214625_R1.H1
  intro n h100 h2
  have := List.all_eq_true.mp A9A214625.reach_all n
    (by rw [List.mem_range']; exact ⟨n - 2, by omega, by omega⟩)
  exact A9A214625.reach_spec 20 n this h2 (by omega)
