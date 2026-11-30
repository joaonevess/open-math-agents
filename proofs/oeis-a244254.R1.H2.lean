import OMAReductions.R_oeis_a244254_R1

namespace A7A244254

open Finset

lemma key (m d : ℕ) : ∃ Q r : ℕ, 0 < Q ∧
    (∀ p : ℕ, p.Prime → p ∣ Q → ∀ i ≤ m, ¬ p ∣ r + i * d) ∧
    (∀ j ≤ m * d, ¬ d ∣ j → ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ p ∣ r + j) := by
  classical
  set J := (Finset.range (m * d + 1)).filter (fun j => ¬ d ∣ j) with hJ
  set P : ℕ → ℕ := fun j => Nat.nth Nat.Prime (m * d + j) with hP
  have hPp : ∀ j, (P j).Prime := fun j => Nat.prime_nth_prime _
  have hPinj : Function.Injective P := by
    intro i j h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  have hPge : ∀ j, m * d + j + 2 ≤ P j := fun j => Nat.add_two_le_nth_prime _
  have hcop : Set.Pairwise (J : Set ℕ) (Function.onFun Nat.Coprime P) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hPp i) (hPp j)).2 (fun h => hij (hPinj h))
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset (fun j => P j - j) P J
    (fun j _ => (hPp j).ne_zero) hcop
  have h1 : ∀ j ∈ J, P j ∣ r + j := by
    intro j hj
    have hle : j ≤ P j := by have := hPge j; omega
    have : r + j ≡ 0 [MOD P j] := (Nat.ModEq.add_right j (hr j hj)).trans (by
      rw [Nat.sub_add_cancel hle]
      exact Nat.modEq_zero_iff_dvd.2 dvd_rfl)
    exact Nat.modEq_zero_iff_dvd.1 this
  refine ⟨∏ j ∈ J, P j, r, Finset.prod_pos (fun j _ => (hPp j).pos), ?_, ?_⟩
  · intro p hp hpQ i hi hpi
    obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpQ
    have hpe : p = P j := (Nat.prime_dvd_prime_iff_eq hp (hPp j)).1 hpj
    have hjJ := hj
    rw [hJ, Finset.mem_filter, Finset.mem_range] at hj
    have hrj := h1 j hjJ
    rw [← hpe] at hrj
    have hb := hPge j
    rw [← hpe] at hb
    have hne : i * d ≠ j := by
      intro h
      exact hj.2 ⟨i, by rw [← h, Nat.mul_comm]⟩
    have hid : i * d ≤ m * d := Nat.mul_le_mul_right d hi
    rcases le_or_gt (i * d) j with h | h
    · have hd : p ∣ (r + j) - (r + i * d) := Nat.dvd_sub hrj hpi
      have h0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hd : p ∣ (r + i * d) - (r + j) := Nat.dvd_sub hpi hrj
      have h0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  · intro j hj hdj
    have hjJ : j ∈ J := by
      rw [hJ, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hdj⟩
    exact ⟨P j, hPp j, Finset.dvd_prod_of_mem _ hjJ, h1 j hjJ⟩

end A7A244254

open A7A244254 in
theorem OMA.solution : OMA.R_oeis_a244254_R1.H2 := by
  intro m hm
  set F := (m + 1).factorial with hF
  have hFpos : 0 < F := Nat.factorial_pos _
  set d := F * (2 * F + 1) with hd
  obtain ⟨Q, r, hQ, hQr, hcov⟩ := key m d
  refine ⟨d, 2 * F, Q, r, by positivity, ?_, hQ, rfl, ?_, hcov⟩
  · rw [show 2 * F * (2 * F + 1) = 2 * d by rw [hd]; ring, Nat.mul_div_cancel_left _ two_pos]
  · intro p hp
    by_cases hpQ : p ∣ Q
    · refine ⟨0, fun i hi h => hQr p hp hpQ i hi ?_⟩
      simpa using h
    · have := Fact.mk hp
      have hQ0 : (Q : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      by_cases hpd : p ∣ d
      · refine ⟨((Q : ZMod p)⁻¹ * (1 - r)).val, fun i hi h => ?_⟩
        rw [← ZMod.natCast_eq_zero_iff] at h hpd
        push_cast at h
        rw [ZMod.natCast_zmod_val, hpd, mul_inv_cancel_left₀ hQ0] at h
        simp at h
      · refine ⟨((Q : ZMod p)⁻¹ * (-(r + (m + 1) * d))).val, fun i hi h => ?_⟩
        rw [← ZMod.natCast_eq_zero_iff] at h
        push_cast at h
        rw [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hQ0] at h
        have h2 : (((m + 1 - i) * d : ℕ) : ZMod p) = 0 := by
          push_cast [Nat.cast_sub (show i ≤ m + 1 by omega)]
          linear_combination (-1 : ZMod p) * h
        rw [ZMod.natCast_eq_zero_iff] at h2
        rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
        · have hle : p ≤ m + 1 - i := Nat.le_of_dvd (by omega) h3
          have : p ∣ F := Nat.dvd_factorial hp.pos (by omega)
          exact hpd (dvd_mul_of_dvd_left this _)
        · exact hpd h3
