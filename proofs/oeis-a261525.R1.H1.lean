import OMAReductions.R_oeis_a261525_R1
import Mathlib

namespace A7A261525

/-- The primes below `142`. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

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

/-- Trial division by the primes below `142`, for `m < 142²`. -/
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

theorem pl_complete {m : ℕ} (hm : m.Prime) (h : m < 20164) : pl m = true := by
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

theorem count_window (p n : ℕ) (h : p + n ≤ 20164) :
    Nat.count (fun k => Nat.Prime (p + k)) n = Nat.count (fun k => pl (p + k) = true) n := by
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  exact ⟨fun hq => pl_complete hq (by omega), pl_sound⟩

/-- A certified second-order gap: `p` prime, exactly two primes in `[p, p + g)`, `p + g` prime. -/
def chk (p g : ℕ) : Bool :=
  pl p && pl (p + g) && Nat.blt (p + g) 20164 && Nat.beq (Nat.count (fun k => pl (p + k) = true) g) 2

theorem wit {p g : ℕ} (h : chk p g = true) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + g = Nat.nth Nat.Prime (m + 1) := by
  simp only [chk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hp, hq⟩, hb⟩, hc⟩ := h
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  have hcnt : Nat.count Nat.Prime (p + g) = Nat.count Nat.Prime p + 2 := by
    rw [Nat.count_add, count_window p g (by omega), hc]
  rw [Nat.add_sub_cancel, Nat.nth_count (pl_sound hp),
    show Nat.count Nat.Prime p + 1 + 1 = Nat.count Nat.Prime (p + g) by omega,
    Nat.nth_count (pl_sound hq)]

end A7A261525

open A7A261525 in
theorem OMA.solution : OMA.R_oeis_a261525_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact wit (p := 3) (by decide +kernel)
  · exact wit (p := 5) (by decide +kernel)
  · exact wit (p := 23) (by decide +kernel)
  · exact wit (p := 19) (by decide +kernel)
  · exact wit (p := 47) (by decide +kernel)
  · exact wit (p := 83) (by decide +kernel)
  · exact wit (p := 211) (by decide +kernel)
  · exact wit (p := 109) (by decide +kernel)
  · exact wit (p := 317) (by decide +kernel)
  · exact wit (p := 619) (by decide +kernel)
  · exact wit (p := 199) (by decide +kernel)
  · exact wit (p := 1373) (by decide +kernel)
  · exact wit (p := 1123) (by decide +kernel)
  · exact wit (p := 1627) (by decide +kernel)
  · exact wit (p := 4751) (by decide +kernel)
  · exact wit (p := 2557) (by decide +kernel)
  · exact wit (p := 3413) (by decide +kernel)
  · exact wit (p := 4289) (by decide +kernel)
  · exact wit (p := 1321) (by decide +kernel)
  · exact wit (p := 2161) (by decide +kernel)
  · exact wit (p := 2477) (by decide +kernel)
