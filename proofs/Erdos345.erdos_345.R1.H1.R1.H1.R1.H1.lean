import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1

namespace A7E345

theorem prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert q S hlt ih =>
    have hqS : q ∉ S := fun h => lt_irrefl q (hlt q h)
    have hS' : ∀ p ∈ S, 2 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcard : S.card + 2 ≤ q := by
      have hsub : S ⊆ Finset.Ico 2 q := fun p hp => Finset.mem_Ico.2 ⟨hS' p hp, hlt p hp⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      have hq : 2 ≤ q := hS q (Finset.mem_insert_self q S)
      omega
    rw [Finset.prod_insert hqS, Finset.prod_insert hqS, Finset.card_insert_of_notMem hqS]
    have ih' := ih hS'
    have h2 : q * (S.card + 1) ≤ (S.card + 1 + 1) * (q - 1) := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    calc q * ∏ p ∈ S, p ≤ q * ((S.card + 1) * ∏ p ∈ S, (p - 1)) := Nat.mul_le_mul_left q ih'
      _ = (q * (S.card + 1)) * ∏ p ∈ S, (p - 1) := by ring
      _ ≤ ((S.card + 1 + 1) * (q - 1)) * ∏ p ∈ S, (p - 1) := Nat.mul_le_mul_right _ h2
      _ = (S.card + 1 + 1) * ((q - 1) * ∏ p ∈ S, (p - 1)) := by ring

theorem totient_bound (d : ℕ) : d ≤ d.totient * (d.primeFactors.card + 1) := by
  have key := Nat.totient_mul_prod_primeFactors d
  have hp := prod_le d.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hpos : 0 < ∏ p ∈ d.primeFactors, (p - 1) := Finset.prod_pos (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega)
  have h : d * ∏ p ∈ d.primeFactors, (p - 1) ≤
      (d.totient * (d.primeFactors.card + 1)) * ∏ p ∈ d.primeFactors, (p - 1) := by
    rw [← key]
    calc d.totient * ∏ p ∈ d.primeFactors, p ≤
        d.totient * ((d.primeFactors.card + 1) * ∏ p ∈ d.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h hpos

theorem card_pf_le_log (d : ℕ) (hd : 0 < d) : d.primeFactors.card ≤ Nat.log 2 d := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ d.primeFactors.card = ∏ p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p :=
      Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

end A7E345

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1.H1 := by
  intro k m hk
  dsimp only
  intro hP
  set L := Nat.log 2 k + 1 with hL
  set τ := k.divisors.card with hτ
  set P := (Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k) with hPdef
  have hτpos : 0 < τ := Finset.card_pos.2 ⟨1, Nat.mem_divisors.2 ⟨one_dvd k, hk.ne'⟩⟩
  have hmaps : ∀ p ∈ P, (fun p => Nat.log 2 (p - 1)) p ∈ Finset.range L := by
    intro p hp
    rw [Finset.mem_range]
    have hp' := Finset.mem_filter.1 hp
    have hle : p - 1 ≤ k := Nat.le_of_dvd hk hp'.2
    have := Nat.log_mono_right (b := 2) hle
    simp only
    omega
  have hcnt : (Finset.range L).card * (4 * L * m) < P.card := by
    rw [Finset.card_range]
    calc L * (4 * L * m) = 4 * L ^ 2 * m := by ring
      _ < P.card := hP
  obtain ⟨j, _, hPj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcnt
  set Pj := P.filter (fun p => Nat.log 2 (p - 1) = j) with hPj_def
  have hPj' : 4 * L * m < Pj.card := hPj
  have memPj : ∀ p ∈ Pj, p.Prime ∧ p ≤ k + 1 ∧ p - 1 ∣ k ∧ Nat.log 2 (p - 1) = j := by
    intro p hp
    have h1 := Finset.mem_filter.1 hp
    have h2 := Finset.mem_filter.1 h1.1
    have h3 := Nat.mem_primesLE.1 h2.1
    exact ⟨h3.2, h3.1, h2.2, h1.2⟩
  refine ⟨2 ^ (j + 1), Pj.image (fun p => p - 1), fun _ => 2 * L * τ, ?_, ?_⟩
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨hpr, _, hdk, hlog⟩ := memPj p hp
    have h2 := hpr.two_le
    refine ⟨by omega, hdk, ?_⟩
    have hpow : 2 ^ j ≤ p - 1 := by
      rw [← hlog]
      exact Nat.pow_log_le_self 2 (by omega)
    calc 2 * L * τ * 2 ^ (j + 1) = 4 * L * τ * 2 ^ j := by ring
      _ ≤ 4 * L * τ * (p - 1) := Nat.mul_le_mul_left _ hpow
  · have hinj : Set.InjOn (fun p => p - 1) (Pj : Set ℕ) := by
      intro a ha b hb hab
      have := (memPj a ha).1.two_le
      have := (memPj b hb).1.two_le
      simp only at hab
      omega
    rw [Finset.sum_image hinj]
    have hterm : ∀ p ∈ Pj, τ ≤ (2 * L * τ * (p - 1).totient / (p - 1) - (p - 1).divisors.card) *
        ((Nat.primesLE (2 ^ (j + 1))).filter (fun q => p - 1 ∣ q - 1)).card := by
      intro p hp
      obtain ⟨hpr, _, hdk, hlog⟩ := memPj p hp
      have h2 := hpr.two_le
      have hd0 : 0 < p - 1 := by omega
      have hlt : p - 1 < 2 ^ (j + 1) := by
        rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hc : 1 ≤ ((Nat.primesLE (2 ^ (j + 1))).filter (fun q => p - 1 ∣ q - 1)).card :=
        Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨by omega, hpr⟩, dvd_refl _⟩⟩
      have hω : (p - 1).primeFactors.card + 1 ≤ L := by
        have h1 := A7E345.card_pf_le_log (p - 1) hd0
        have h2 := Nat.log_mono_right (b := 2) (Nat.le_of_dvd hk hdk)
        omega
      have htot : p - 1 ≤ (p - 1).totient * L :=
        le_trans (A7E345.totient_bound (p - 1)) (Nat.mul_le_mul_left _ hω)
      have hdiv : 2 * τ ≤ 2 * L * τ * (p - 1).totient / (p - 1) := by
        rw [Nat.le_div_iff_mul_le hd0]
        calc 2 * τ * (p - 1) ≤ 2 * τ * ((p - 1).totient * L) := Nat.mul_le_mul_left _ htot
          _ = 2 * L * τ * (p - 1).totient := by ring
      have hτd : (p - 1).divisors.card ≤ τ :=
        Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' hdk)
      have hA : τ ≤ 2 * L * τ * (p - 1).totient / (p - 1) - (p - 1).divisors.card := by omega
      calc τ = τ * 1 := (mul_one τ).symm
        _ ≤ _ := Nat.mul_le_mul hA hc
    calc 4 * L * τ * m = 4 * L * m * τ := by ring
      _ < Pj.card * τ := Nat.mul_lt_mul_of_pos_right hPj' hτpos
      _ = ∑ p ∈ Pj, τ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hterm
