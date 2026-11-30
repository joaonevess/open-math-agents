import OMAReductions.R_oeis_a237839_R1

namespace A5PL

/-- The primes below `142`. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

/-- Every number in `[2, 142)` outside `L` has a smaller divisor in `L`, and `L` lies in `[2, 142)`. -/
theorem L_ok : ((List.range 142).all fun d => Nat.blt d 2 || L.contains d ||
    L.any fun e => Nat.blt e d && Nat.beq (d % e) 0) = true ∧
    (L.all fun e => Nat.ble 2 e) = true := by decide +kernel

theorem mem_L {q : ℕ} (hq : q.Prime) (h : q < 142) : q ∈ L := by
  have h1 := L_ok.1
  have h2 := L_ok.2
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.blt_eq, List.contains_iff_mem,
    List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h1 h2
  rcases h1 q h with (h | h) | ⟨e, he, hlt, hmod⟩
  · exact absurd hq.two_le (by omega)
  · exact h
  · have he2 := h2 e he
    have hdvd : e ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hq).1 hdvd with rfl | rfl <;> omega

/-- Sound trial division by the primes below `142`, for `m < 142²`. -/
def pl (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.blt m 20164 && L.all fun d => Nat.blt m (d * d) || !(Nat.beq (m % d) 0)

theorem pl_sound {m : ℕ} (h : pl m = true) : m.Prime := by
  simp only [pl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h2, hK⟩, hall⟩ := h
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hnp : ¬ m.Prime := fun hp => hne hp.minFac_eq
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hlt : m.minFac < 142 := by
    by_contra hge
    rw [not_lt] at hge
    have : 142 * 142 ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hge hge
    omega
  rcases hall _ (mem_L hp hlt) with h | h
  · rw [sq] at hsq; omega
  · exact Nat.ne_of_beq_eq_false h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

end A5PL

namespace A5A237839
open OMA.S_oeis_a237839

def WL : List (ℕ × ℕ) := [(3, 4), (3, 0), (2, 5), (2, 5), (2, 4), (4, 0), (3, 4), (1, 3), (1, 3),
    (1, 3), (1, 10), (1, 2), (1, 2), (2, 15), (2, 8), (2, 13), (2, 7), (7, 12), (11, 12), (6, 11),
    (6, 10), (10, 0), (10, 25), (9, 24), (5, 9), (1, 5), (1, 8), (1, 8), (1, 8), (1, 8), (1, 19),
    (1, 4), (1, 4), (1, 4), (1, 7), (1, 30), (1, 6), (6, 16), (6, 28), (6, 15), (6, 27), (26, 27),
    (3, 14), (3, 14), (3, 5), (3, 5), (5, 13), (5, 23), (5, 23), (5, 22), (12, 22), (21, 22), (21,
    42), (21, 34), (20, 21), (11, 20), (4, 20), (4, 19), (4, 19), (4, 19), (4, 18), (4, 10), (4,
    18), (4, 18), (17, 18), (2, 17), (2, 17), (2, 17), (2, 9), (2, 9), (2, 16), (16, 52), (16,
    31), (15, 0), (15, 30), (15, 30), (3, 15), (3, 8), (3, 8), (3, 14), (3, 14), (3, 14), (3, 14),
    (3, 14), (3, 22), (3, 13), (13, 26), (13, 26), (7, 13), (7, 13), (7, 13), (25, 41), (12, 67),
    (12, 20), (12, 24), (12, 24), (12, 39), (12, 63), (12, 19), (23, 38), (62, 0)]

def twc (x : ℕ) : ℕ :=
  ((List.range (x + 1)).filter (fun p => A5PL.pl p && A5PL.pl (p + 2))).length

theorem pl_complete {m : ℕ} (hm : m.Prime) (h : m < 20164) : A5PL.pl m = true := by
  have h2 := A5PL.L_ok.2
  simp only [List.all_eq_true, Nat.ble_eq] at h2
  simp only [A5PL.pl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨hm.two_le, h⟩, fun d hd => ?_⟩
  by_cases hmod : m % d = 0
  · left
    have hd2 : 2 ≤ d := h2 d hd
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hm).1 hdvd with rfl | rfl
    · omega
    · nlinarith
  · right
    cases hb : Nat.beq (m % d) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hmod

theorem pl_iff {m : ℕ} (h : m < 20164) : A5PL.pl m = true ↔ m.Prime :=
  ⟨A5PL.pl_sound, fun hm => pl_complete hm h⟩

theorem T_eq {x : ℕ} (hx : x + 2 < 20164) : T x = twc x := by
  unfold T twc
  rw [Finset.card_def, Finset.filter_val, Finset.range_val]
  show Multiset.card (Multiset.filter _ ((List.range (x + 1) : List ℕ) : Multiset ℕ)) = _
  rw [Multiset.filter_coe, Multiset.coe_card]
  congr 1
  apply List.filter_congr
  intro p hp
  have hp' : p < x + 1 := List.mem_range.mp hp
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, pl_iff (show p < 20164 by omega),
    pl_iff (show p + 2 < 20164 by omega)]

def good (n k : ℕ) : Bool :=
  Nat.ble 1 k && Nat.ble k n && A5PL.pl (twc (k * n)) && A5PL.pl (twc (k * n) + 2)

def okn (n : ℕ) : Bool :=
  good n (WL.getD (n - 4) (0, 0)).1 &&
    (([5, 9, 25, 77, 104].contains n) ||
      (good n (WL.getD (n - 4) (0, 0)).2 &&
        !(Nat.beq (WL.getD (n - 4) (0, 0)).1 (WL.getD (n - 4) (0, 0)).2)))

theorem chk : (List.range 101).all (fun i => okn (i + 4)) = true := by decide +kernel

theorem good_mem {n k : ℕ} (hn : n ≤ 104) (h : good n k = true) :
    k ∈ (Finset.Icc 1 n).filter (fun k => (T (k * n)).Prime ∧ (T (k * n) + 2).Prime) := by
  simp only [good, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hkn : k * n ≤ 104 * 104 := Nat.mul_le_mul (by omega) hn
  rw [Finset.mem_filter, Finset.mem_Icc, T_eq (by omega)]
  exact ⟨⟨h1, h2⟩, A5PL.pl_sound h3, A5PL.pl_sound h4⟩

theorem main_fin : ∀ n : ℕ, 3 < n → n ≤ 104 →
    0 < a n ∧ (a n = 1 → n ∈ ({5, 9, 25, 77, 104} : Finset ℕ)) := by
  intro n h3 h104
  have hc := chk
  simp only [List.all_eq_true, List.mem_range] at hc
  have ho := hc (n - 4) (by omega)
  rw [show n - 4 + 4 = n by omega] at ho
  simp only [okn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ho
  obtain ⟨hg1, hrest⟩ := ho
  have hm1 := good_mem h104 hg1
  have hpos : 0 < a n := Finset.card_pos.mpr ⟨_, hm1⟩
  refine ⟨hpos, fun ha => ?_⟩
  rcases hrest with hin | ⟨hg2, hne⟩
  · simpa using hin
  · have hm2 := good_mem h104 hg2
    have hlt : 1 < a n := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, Nat.ne_of_beq_eq_false hne⟩
    omega

end A5A237839

theorem OMA.solution : OMA.R_oeis_a237839_R1.H1 := A5A237839.main_fin
