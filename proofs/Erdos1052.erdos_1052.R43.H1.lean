import OMAReductions.R_Erdos1052_erdos_1052_R43
import Mathlib

open Finset
open OMA.R_Erdos1052_erdos_1052_R43 (mem_udiv ppart_mem_udiv eq_ppart_of_mem_udiv
  primeFactors_ppart factorization_of_mem_udiv)

namespace A7E1052R43

lemma card_U (n : ℕ) (hn : n ≠ 0) :
    (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).card =
      2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))

lemma inv_mem {n d : ℕ} (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    n / d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ∧ n / (n / d) = d := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have e : n / (n / d) = d := Nat.div_div_self hd hn
  refine ⟨mem_udiv.mpr ⟨Nat.div_dvd_of_dvd hd, hn, ?_⟩, e⟩
  rw [e]
  exact hc.symm

lemma sq_ne {n d : ℕ} (hn : 2 ≤ n)
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) : d ^ 2 ≠ n := by
  intro hsq
  obtain ⟨hd, hn0, hc⟩ := mem_udiv.mp h
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have e : n / d = d := by rw [← hsq, sq, Nat.mul_div_cancel _ hd0]
  rw [e, Nat.coprime_self] at hc
  subst hc
  norm_num at hsq
  omega

lemma low_iff {n d : ℕ} (hd : d ∣ n) (hn : n ≠ 0) : d ^ 2 < n ↔ n < (n / d) ^ 2 := by
  have he : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  have he0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hd0
  constructor
  · intro h
    have h1 : d * d < d * (n / d) := by rw [he, ← sq]; exact h
    have h2 : d < n / d := Nat.lt_of_mul_lt_mul_left h1
    calc n = d * (n / d) := he.symm
      _ < (n / d) * (n / d) := Nat.mul_lt_mul_of_pos_right h2 he0
      _ = (n / d) ^ 2 := (sq _).symm
  · intro h
    have h1 : (n / d) * d < (n / d) * (n / d) := by rw [mul_comm, he, ← sq]; exact h
    have h2 : d < n / d := Nat.lt_of_mul_lt_mul_left h1
    rw [sq]
    calc d * d < d * (n / d) := Nat.mul_lt_mul_of_pos_left h2 hd0
      _ = n := he

lemma split (n : ℕ) (hn : 2 ≤ n) :
    (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).card =
      2 * ((Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).filter
        (fun d => d ^ 2 < n)).card ∧
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∑ d ∈ (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).filter
        (fun d => d ^ 2 < n), (d + n / d) := by
  set U := Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors with hU
  have hi : ∀ a ∈ U.filter (fun d => d ^ 2 < n), n / a ∈ U.filter (fun d => ¬ d ^ 2 < n) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    obtain ⟨hm, e⟩ := inv_mem ha.1
    refine ⟨hm, ?_⟩
    have := (low_iff (mem_udiv.mp ha.1).1 (by omega)).mp ha.2
    omega
  have hj : ∀ a ∈ U.filter (fun d => ¬ d ^ 2 < n), n / a ∈ U.filter (fun d => d ^ 2 < n) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    obtain ⟨hm, e⟩ := inv_mem ha.1
    refine ⟨hm, ?_⟩
    have hne := sq_ne hn ha.1
    have hlt : n < a ^ 2 := by omega
    rw [low_iff (mem_udiv.mp hm).1 (by omega), e]
    exact hlt
  have linv : ∀ a ∈ U.filter (fun d => d ^ 2 < n), n / (n / a) = a :=
    fun a ha => (inv_mem (Finset.mem_filter.mp ha).1).2
  have rinv : ∀ a ∈ U.filter (fun d => ¬ d ^ 2 < n), n / (n / a) = a :=
    fun a ha => (inv_mem (Finset.mem_filter.mp ha).1).2
  constructor
  · rw [← Finset.card_filter_add_card_filter_not (s := U) (fun d => d ^ 2 < n)]
    have : (U.filter (fun d => ¬ d ^ 2 < n)).card = (U.filter (fun d => d ^ 2 < n)).card :=
      (Finset.card_nbij' (fun a => n / a) (fun a => n / a) hj hi rinv linv)
    omega
  · rw [← Finset.sum_filter_add_sum_filter_not U (fun d => d ^ 2 < n), Finset.sum_add_distrib]
    congr 1
    exact (Finset.sum_nbij' (fun a => n / a) (fun a => n / a) hi hj linv rinv
      (fun a _ => rfl)).symm

lemma pair_bound (c d e : ℕ) (hd : c ≤ d) (he : c ≤ e) : c * (d + e) ≤ d * e + c * c := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le he
  nlinarith [Nat.zero_le (a * b)]

end A7E1052R43

open A7E1052R43 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R43.H1 := by
  intro n hn
  dsimp only
  obtain ⟨hcard, hsum⟩ := split n hn
  have hcU := card_U n (by omega)
  have hω : 1 ≤ n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hlow : ((Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).filter
      (fun d => d ^ 2 < n)).card = 2 ^ (n.primeFactors.card - 1) := by
    have e : 2 ^ n.primeFactors.card = 2 * 2 ^ (n.primeFactors.card - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  refine ⟨fun d hd => sq_ne hn hd, hlow, hsum, ?_⟩
  intro h4 h2n
  set U := Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors with hU
  have h1mem : 1 ∈ U.filter (fun d => d ^ 2 < n) := by
    rw [Finset.mem_filter, mem_udiv]
    refine ⟨⟨one_dvd n, by omega, Nat.coprime_one_left _⟩, by omega⟩
  have hsplit := Finset.add_sum_erase (U.filter (fun d => d ^ 2 < n)) (fun d => d + n / d) h1mem
  simp only [Nat.div_one] at hsplit
  have hS : ∑ d ∈ (U.filter (fun d => d ^ 2 < n)).erase 1, (d + n / d) = n - 1 := by omega
  -- each paired element has both members at least `c`
  have hmem : ∀ d ∈ (U.filter (fun d => d ^ 2 < n)).erase 1,
      d ∣ n ∧ d * (n / d) = n ∧ d < n / d ∧ d ≠ 1 ∧ (2 ∣ d → 16 ≤ d) := by
    intro d hd
    rw [Finset.mem_erase, Finset.mem_filter] at hd
    obtain ⟨hne1, hU', hsq⟩ := hd
    obtain ⟨hdv, hn0, _⟩ := mem_udiv.mp hU'
    have he : d * (n / d) = n := Nat.mul_div_cancel' hdv
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdv (by omega)
    have hlt : d < n / d := by
      have h1 : d * d < d * (n / d) := by rw [he, ← sq]; exact hsq
      exact Nat.lt_of_mul_lt_mul_left h1
    refine ⟨hdv, he, hlt, hne1, fun h2 => ?_⟩
    have h2pf : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
    have hf := factorization_of_mem_udiv hU' 2
    rw [if_pos h2pf] at hf
    have hpow : 2 ^ 4 ∣ d := by
      have := Nat.ordProj_dvd d 2
      rw [hf] at this
      exact dvd_trans (pow_dvd_pow 2 h4) this
    have := Nat.le_of_dvd hd0 hpow
    norm_num at this
    exact this
  have hcard_erase : ((U.filter (fun d => d ^ 2 < n)).erase 1).card =
      2 ^ (n.primeFactors.card - 1) - 1 := by
    rw [Finset.card_erase_of_mem h1mem, hlow]
  have bound : ∀ c : ℕ, (∀ d ∈ (U.filter (fun d => d ^ 2 < n)).erase 1, c ≤ d) →
      c * (n - 1) ≤ (2 ^ (n.primeFactors.card - 1) - 1) * (n + c * c) := by
    intro c hc
    calc c * (n - 1) = ∑ d ∈ (U.filter (fun d => d ^ 2 < n)).erase 1, c * (d + n / d) := by
          rw [← hS, Finset.mul_sum]
      _ ≤ ∑ d ∈ (U.filter (fun d => d ^ 2 < n)).erase 1, (n + c * c) := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨_, he, hlt, _, _⟩ := hmem d hd
          have hcd := hc d hd
          have := pair_bound c d (n / d) hcd (by omega)
          rw [he] at this
          exact this
      _ = ((U.filter (fun d => d ^ 2 < n)).erase 1).card * (n + c * c) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (2 ^ (n.primeFactors.card - 1) - 1) * (n + c * c) := by rw [hcard_erase]
  refine ⟨hS, ?_, ?_⟩
  · have := bound 3 (fun d hd => by
      obtain ⟨_, _, _, hne1, h16⟩ := hmem d hd
      rcases Nat.even_or_odd d with hev | hodd
      · have := h16 (even_iff_two_dvd.mp hev); omega
      · obtain ⟨m, hm⟩ := hodd
        omega)
    simpa using this
  · intro h3
    have := bound 5 (fun d hd => by
      obtain ⟨hdv, _, _, hne1, h16⟩ := hmem d hd
      have hne3 : d ≠ 3 := by
        rintro rfl
        exact h3 hdv
      rcases Nat.even_or_odd d with hev | hodd
      · have := h16 (even_iff_two_dvd.mp hev); omega
      · obtain ⟨m, hm⟩ := hodd
        omega)
    simpa using this
