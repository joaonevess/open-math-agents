import OMAReductions.R_oeis_a401805_R1
import Mathlib

namespace A7P401805

/-- The primes below `223`. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211]

theorem L_ok : ((List.range 223).all fun d => Nat.blt d 2 || L.contains d ||
    L.any fun e => Nat.blt e d && Nat.beq (d % e) 0) = true ∧
    (L.all fun e => Nat.ble 2 e) = true := by decide +kernel

theorem mem_L {q : ℕ} (hq : q.Prime) (h : q < 223) : q ∈ L := by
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

/-- Trial division by the primes below `223`, for `m < 223²`. -/
def pl (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.blt m 49729 && L.all fun d => Nat.blt m (d * d) || !(Nat.beq (m % d) 0)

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
  have hlt : m.minFac < 223 := by
    by_contra hge
    rw [not_lt] at hge
    have : 223 * 223 ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hge hge
    omega
  rcases hall _ (mem_L hp hlt) with h | h
  · rw [sq] at hsq; omega
  · exact Nat.ne_of_beq_eq_false h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

theorem pl_complete {m : ℕ} (hm : m.Prime) (h : m < 49729) : pl m = true := by
  have h2 := L_ok.2
  simp only [List.all_eq_true, Nat.ble_eq] at h2
  simp only [pl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨hm.two_le, h⟩, fun d hd => ?_⟩
  by_cases hdm : m < d * d
  · exact Or.inl hdm
  · right
    cases hb : Nat.beq (m % d) 0
    · rfl
    · exfalso
      have hmod : m % d = 0 := Nat.eq_of_beq_eq_true hb
      have hd2 := h2 d hd
      rcases (Nat.dvd_prime hm).1 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · omega
      · rw [h1] at hdm hd2
        have : m * 2 ≤ m * m := Nat.mul_le_mul_left m hd2
        omega

def exc : List ℕ := [739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807]

def good (p : ℕ) : Bool :=
  (List.range 72).any fun m => Nat.ble ((3 * m + 1) * (3 * m + 2) + 5) p &&
    pl (p - (3 * m + 1) * (3 * m + 2)) && pl (p - (3 * m + 1) * (3 * m + 2) + 2)

def ok (p : ℕ) : Bool := !(Nat.beq (p % 6) 1) || !(pl p) || exc.contains p || good p

def allBelow (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => ok (a + n) && allBelow a n

theorem allBelow_sound (a n : ℕ) (h : allBelow a n = true) : ∀ i < n, ok (a + i) = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

theorem c0 : allBelow 0 4000 = true := by decide +kernel

theorem c1 : allBelow 4000 4000 = true := by decide +kernel

theorem c2 : allBelow 8000 4000 = true := by decide +kernel

theorem c3 : allBelow 12000 4000 = true := by decide +kernel

theorem c4 : allBelow 16000 4000 = true := by decide +kernel

theorem c5 : allBelow 20000 4000 = true := by decide +kernel

theorem c6 : allBelow 24000 4000 = true := by decide +kernel

theorem c7 : allBelow 28000 4000 = true := by decide +kernel

theorem c8 : allBelow 32000 4000 = true := by decide +kernel

theorem c9 : allBelow 36000 4000 = true := by decide +kernel

theorem c10 : allBelow 40000 4000 = true := by decide +kernel

theorem c11 : allBelow 44000 2808 = true := by decide +kernel

theorem all_ok (p : ℕ) (hp : p < 46808) : ok p = true := by
  by_cases h0 : p < 4000
  · have := allBelow_sound 0 4000 c0 (p - 0) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h1 : p < 8000
  · have := allBelow_sound 4000 4000 c1 (p - 4000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h2 : p < 12000
  · have := allBelow_sound 8000 4000 c2 (p - 8000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h3 : p < 16000
  · have := allBelow_sound 12000 4000 c3 (p - 12000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h4 : p < 20000
  · have := allBelow_sound 16000 4000 c4 (p - 16000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h5 : p < 24000
  · have := allBelow_sound 20000 4000 c5 (p - 20000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h6 : p < 28000
  · have := allBelow_sound 24000 4000 c6 (p - 24000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h7 : p < 32000
  · have := allBelow_sound 28000 4000 c7 (p - 28000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h8 : p < 36000
  · have := allBelow_sound 32000 4000 c8 (p - 32000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h9 : p < 40000
  · have := allBelow_sound 36000 4000 c9 (p - 36000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h10 : p < 44000
  · have := allBelow_sound 40000 4000 c10 (p - 40000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases h11 : p < 46808
  · have := allBelow_sound 44000 2808 c11 (p - 44000) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  omega

theorem main_fin : ∀ p : ℕ, p.Prime → p % 6 = 1 → p ≤ 46807 →
    p ∉ ({739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807} : Set ℕ) →
    ∃ m : ℕ, (3 * m + 1) * (3 * m + 2) + 5 ≤ p ∧
      (p - (3 * m + 1) * (3 * m + 2)).Prime ∧
      (p - (3 * m + 1) * (3 * m + 2) + 2).Prime := by
  intro p hp h6 hle hexc
  have hok := all_ok p (by omega)
  have hpl := pl_complete hp (by omega)
  have hnexc : exc.contains p = false := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hexc
    simp only [exc, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq]
    omega
  simp only [ok, hpl, hnexc, h6, Nat.beq_refl, Bool.not_true, Bool.false_or] at hok
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨m, -, ⟨h1, h2⟩, h3⟩ := hok
  exact ⟨m, h1, pl_sound h2, pl_sound h3⟩

end A7P401805

theorem OMA.solution : OMA.R_oeis_a401805_R1.H1 := A7P401805.main_fin
