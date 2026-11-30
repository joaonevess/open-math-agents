import OMAReductions.R_Erdos727_erdos_727_R1_H4_R1
import Mathlib

namespace A8E727

open Finset

theorem prod_range_two_mul (f : ℕ → ℕ) (k : ℕ) :
    ∏ i ∈ range (2 * k), f i = ∏ j ∈ range k, (f (2 * j) * f (2 * j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
      prod_range_succ]
    ring

theorem two_pow_dvd (d : ℕ) : 2 ^ d ∣ (2 * d).factorial := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, mul_comm (2 ^ k) 2]
    exact Nat.mul_dvd_mul ⟨k + 1, by ring⟩ (dvd_mul_of_dvd_right ih _)

theorem prod_dist (j0 m : ℕ) :
    ∏ j ∈ (range (j0 + 1 + m)).erase j0, ((j0 - j) + (j - j0)) =
      j0.factorial * m.factorial := by
  induction m with
  | zero =>
    rw [add_zero, range_add_one, erase_insert (by simp)]
    have : ∏ j ∈ range j0, ((j0 - j) + (j - j0)) = ∏ j ∈ range j0, ((j0 - 1 - j) + 1) := by
      refine prod_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj; omega
    rw [this, Nat.factorial_zero, mul_one]
    exact (prod_range_reflect (fun j => j + 1) j0).trans (prod_range_add_one_eq_factorial j0)
  | succ m ih =>
    rw [show j0 + 1 + (m + 1) = (j0 + 1 + m) + 1 by ring, range_add_one,
      erase_insert_of_ne (by omega), prod_insert (by simp), ih, Nat.factorial_succ]
    rw [show j0 - (j0 + 1 + m) + (j0 + 1 + m - j0) = m + 1 by omega]
    ring

theorem kummer (p n j a : ℕ) (hp : p.Prime) (hj : 2 * j + 3 ≤ p) (hjn : 2 * j + 1 ≤ 2 * n)
    (ha : p ^ a ∣ 2 * n - (2 * j + 1)) : a ≤ n.centralBinom.factorization p := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (k := n) (n := 2 * n) (b := a + Nat.log p (2 * n) + 1) (by omega)
      (by omega)]
  have hsub : Ico 1 (a + 1) ⊆ (Ico 1 (a + Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i) := by
    intro i hi
    rw [mem_Ico] at hi
    rw [mem_filter, mem_Ico]
    refine ⟨⟨hi.1, by omega⟩, ?_⟩
    rw [show 2 * n - n = n by omega]
    have hpi : p ^ i ∣ 2 * n - (2 * j + 1) := (pow_dvd_pow p (by omega)).trans ha
    have hq : p ≤ p ^ i := Nat.le_self_pow (by omega) p
    set q := p ^ i with hqdef
    obtain ⟨c, hc⟩ := hpi
    have hc2 : 2 * n = 2 * j + 1 + q * c := by rw [← hc]; omega
    have hmod : n % q + q * (n / q) = n := Nat.mod_add_div n q
    set m := n % q with hm
    set t := n / q with ht
    by_contra hlt
    push Not at hlt
    have hint : (q : ℤ) ∣ 2 * (m : ℤ) - (2 * j + 1) := by
      refine ⟨c - 2 * t, ?_⟩
      have h1 : (2 * n : ℤ) = 2 * j + 1 + q * c := by exact_mod_cast hc2
      have h2 : (m : ℤ) + q * t = n := by exact_mod_cast hmod
      linear_combination h1 + 2 * h2
    have habs : |2 * (m : ℤ) - (2 * j + 1)| < q := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hint habs
    omega
  calc a = (Ico 1 (a + 1)).card := by simp
    _ ≤ _ := card_le_card hsub

theorem solution_aux (d n : ℕ) (hd : 4 ≤ d) (hn : 3 * d ≤ n)
    (hw : n.descFactorial (3 * d) ∣ n.centralBinom)
    (hbad : ¬ n.factorial ^ 2 ∣ (2 * (n - d)).factorial) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ 2 * d - 1 ∧ ∃ i < d, ∃ j < d, Nat.ModEq p n i ∧
      Nat.ModEq (p ^ (1 + ((2 * d).factorial.factorization p -
        (d - 1).factorial.factorization p))) (2 * n) (2 * j + 1) := by
  have hC0 : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hF1 : n.factorial ^ 2 ≠ 0 := by positivity
  have hF2 : (2 * (n - d)).factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [← Nat.factorization_le_iff_dvd hF1 hF2, Finsupp.le_def] at hbad
  push Not at hbad
  obtain ⟨p, hplt⟩ := hbad
  have hp : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime _ hnp,
      Nat.factorization_eq_zero_of_not_prime _ hnp] at hplt
    exact lt_irrefl 0 hplt
  have fm : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
      (a * b).factorization p = a.factorization p + b.factorization p := by
    intro a b ha hb; rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  set O := ∏ j ∈ range d, (2 * n - (2 * j + 1)) with hOdef
  have hx0 : ∀ j ∈ range d, 2 * n - (2 * j + 1) ≠ 0 := by
    intro j hj; rw [mem_range] at hj; omega
  have hO0 : O ≠ 0 := prod_ne_zero_iff.mpr hx0
  have hA0 : n.descFactorial d ≠ 0 := by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hB0 : (n - d).descFactorial (2 * d) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hD2 : (2 * n).descFactorial (2 * d) = 2 ^ d * n.descFactorial d * O := by
    have e1 : (2 * n).descFactorial (2 * d) =
        ∏ j ∈ range d, ((2 * n - 2 * j) * (2 * n - (2 * j + 1))) := by
      rw [Nat.descFactorial_eq_prod_range, prod_range_two_mul (fun i => 2 * n - i)]
    have e2 : ∀ j ∈ range d, 2 * n - 2 * j = 2 * (n - j) := fun j _ => by omega
    rw [e1, prod_mul_distrib, prod_congr rfl e2, prod_mul_distrib, prod_const, card_range,
      Nat.descFactorial_eq_prod_range]
  have hD3 : n.descFactorial (3 * d) = n.descFactorial d * (n - d).descFactorial (2 * d) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range, show 3 * d = d + 2 * d by ring, prod_range_add]
    congr 1
    exact prod_congr rfl (fun x _ => by omega)
  -- valuations
  have k1 : (2 * (n - d)).factorial.factorization p +
      ((2 * n).descFactorial (2 * d)).factorization p = (2 * n).factorial.factorization p := by
    rw [← fm _ _ hF2 (by rw [hD2]; positivity), show 2 * (n - d) = 2 * n - 2 * d by omega,
      Nat.factorial_mul_descFactorial (by omega)]
  have k2 : n.centralBinom.factorization p + n.factorial.factorization p +
      n.factorial.factorization p = (2 * n).factorial.factorization p := by
    rw [← fm _ _ hC0 (Nat.factorial_ne_zero _), ← fm _ _ (by positivity) (Nat.factorial_ne_zero _),
      Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [this]
  have k3 : (n.factorial ^ 2).factorization p = 2 * n.factorial.factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have k4 : (n.descFactorial (3 * d)).factorization p ≤ n.centralBinom.factorization p :=
    (Nat.factorization_le_iff_dvd (by rw [hD3]; positivity) hC0).mpr hw p
  have k5 : ((2 * n).descFactorial (2 * d)).factorization p =
      d * (2 : ℕ).factorization p + (n.descFactorial d).factorization p + O.factorization p := by
    rw [hD2, fm _ _ (by positivity) hO0, fm _ _ (by positivity) hA0, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
  have k6 : (n.descFactorial (3 * d)).factorization p =
      (n.descFactorial d).factorization p + ((n - d).descFactorial (2 * d)).factorization p := by
    rw [hD3, fm _ _ hA0 hB0]
  have k7 : (2 * d).factorial.factorization p ≤ ((n - d).descFactorial (2 * d)).factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hB0).mpr
      (Nat.factorial_dvd_descFactorial _ _) p
  set A := (n.descFactorial d).factorization p with hAdef
  set B := ((n - d).descFactorial (2 * d)).factorization p with hBdef
  set Os := O.factorization p with hOsdef
  set VC := n.centralBinom.factorization p with hVCdef
  -- p = 2 is impossible
  have hp2 : p ≠ 2 := by
    rintro rfl
    have v2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have vO : Os = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      obtain ⟨j, hj, hdj⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
      rw [mem_range] at hj
      omega
    have vF : d ≤ (2 * d).factorial.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp (two_pow_dvd d)
    rw [v2] at k5
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have v2 : (2 : ℕ).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h; have := Nat.le_of_dvd two_pos h; omega
  rw [v2] at k5
  -- failure: A + Os > VC ≥ A + B
  have hfail : VC < A + Os := by omega
  have hOsB : B < Os := by omega
  set r := n % p with hrdef
  have hrp : r < p := Nat.mod_lt n hp.pos
  have hnr : r + p * (n / p) = n := Nat.mod_add_div n p
  have dvd_r : ∀ j, j < d → p ∣ 2 * n - (2 * j + 1) → (p : ℤ) ∣ 2 * (r : ℤ) - (2 * j + 1) := by
    intro j hj hdj
    obtain ⟨c, hc⟩ := hdj
    have h1 : 2 * n = 2 * j + 1 + p * c := by rw [← hc]; omega
    refine ⟨c - 2 * (n / p : ℕ), ?_⟩
    have h1' : (2 * n : ℤ) = 2 * j + 1 + p * c := by exact_mod_cast h1
    have h2' : (r : ℤ) + p * ((n / p : ℕ) : ℤ) = n := by exact_mod_cast hnr
    linear_combination h1' + 2 * h2'
  have hrd : r < d := by
    by_contra hrd
    push Not at hrd
    have vA : A = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [Nat.descFactorial_eq_prod_range]
      intro h
      obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
      rw [mem_range] at hi
      obtain ⟨c, hc⟩ := hdi
      have h1 : n = i + p * c := by rw [← hc]; omega
      have hint : (p : ℤ) ∣ (r : ℤ) - i := by
        refine ⟨c - (n / p : ℕ), ?_⟩
        have h1' : (n : ℤ) = i + p * c := by exact_mod_cast h1
        have h2' : (r : ℤ) + p * ((n / p : ℕ) : ℤ) = n := by exact_mod_cast hnr
        linear_combination h1' + h2'
      have habs : |(r : ℤ) - i| < p := by rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hint habs
      omega
    have vO : Os ≤ VC := by
      by_cases hex : ∃ j0 ∈ range d, p ∣ 2 * n - (2 * j0 + 1)
      · obtain ⟨j0, hj0, hdj0⟩ := hex
        have uniq : ∀ j ∈ range d, p ∣ 2 * n - (2 * j + 1) → 2 * j + 1 + p = 2 * r := by
          intro j hj hdj
          rw [mem_range] at hj
          obtain ⟨k, hk⟩ := dvd_r j hj hdj
          have hk1 : 0 < k := by
            by_contra h
            push Not at h
            have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
            omega
          have hk2 : k < 2 := by
            by_contra h
            push Not at h
            have : (p : ℤ) * 2 ≤ p * k := mul_le_mul_of_nonneg_left h (by positivity)
            omega
          have hk3 : k = 1 := by omega
          rw [hk3] at hk
          omega
        have hsumO : Os = (2 * n - (2 * j0 + 1)).factorization p := by
          rw [hOsdef, hOdef, Nat.factorization_prod hx0, Finsupp.finsetSum_apply]
          rw [sum_eq_single_of_mem j0 hj0]
          intro j hj hne
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hdj
          have e1 := uniq j hj hdj
          have e2 := uniq j0 hj0 hdj0
          omega
        rw [hsumO]
        have e2 := uniq j0 hj0 hdj0
        rw [mem_range] at hj0
        exact kummer p n j0 _ hp (by omega) (by omega) (Nat.ordProj_dvd _ _)
      · have : Os = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro h
          obtain ⟨j, hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
          exact hex ⟨j, hj, hdj⟩
        omega
    omega
  have hp2d : p ≤ 2 * d - 1 := by
    by_contra h
    push Not at h
    have : Os = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hO
      obtain ⟨j, hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hO
      rw [mem_range] at hj
      have hint := dvd_r j hj hdj
      have habs : |2 * (r : ℤ) - (2 * j + 1)| < p := by rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hint habs
      omega
    omega
  -- the term of largest valuation
  obtain ⟨j0, hj0, hmax⟩ := exists_max_image (range d)
    (fun j => (2 * n - (2 * j + 1)).factorization p) ⟨0, by rw [mem_range]; omega⟩
  have hle : ∀ j ∈ (range d).erase j0, (2 * n - (2 * j + 1)).factorization p ≤
      ((j0 - j) + (j - j0)).factorization p := by
    intro j hj
    obtain ⟨hne, hjd⟩ := mem_erase.mp hj
    have h1 : p ^ (2 * n - (2 * j + 1)).factorization p ∣ 2 * n - (2 * j + 1) :=
      Nat.ordProj_dvd _ _
    have h2 : p ^ (2 * n - (2 * j + 1)).factorization p ∣ 2 * n - (2 * j0 + 1) :=
      (pow_dvd_pow p (hmax j hjd)).trans (Nat.ordProj_dvd _ _)
    have hcop : Nat.Coprime (p ^ (2 * n - (2 * j + 1)).factorization p) 2 :=
      Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
    rw [mem_range] at hj0 hjd
    have h3 : p ^ (2 * n - (2 * j + 1)).factorization p ∣ 2 * ((j0 - j) + (j - j0)) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.dvd_sub h1 h2
        rw [show 2 * n - (2 * j + 1) - (2 * n - (2 * j0 + 1)) = 2 * ((j0 - j) + (j - j0)) by
          omega] at this
        exact this
      · have := Nat.dvd_sub h2 h1
        rw [show 2 * n - (2 * j0 + 1) - (2 * n - (2 * j + 1)) = 2 * ((j0 - j) + (j - j0)) by
          omega] at this
        exact this
    have h4 := hcop.dvd_of_dvd_mul_left h3
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp h4
  have hOs : Os = (2 * n - (2 * j0 + 1)).factorization p +
      ∑ j ∈ (range d).erase j0, (2 * n - (2 * j + 1)).factorization p := by
    rw [hOsdef, hOdef, Nat.factorization_prod hx0, Finsupp.finsetSum_apply]
    exact (add_sum_erase _ _ hj0).symm
  have hδ0 : ∀ j ∈ (range d).erase j0, (j0 - j) + (j - j0) ≠ 0 := by
    intro j hj
    have := (mem_erase.mp hj).1
    omega
  have hprod : ∑ j ∈ (range d).erase j0, ((j0 - j) + (j - j0)).factorization p =
      (∏ j ∈ (range d).erase j0, ((j0 - j) + (j - j0))).factorization p := by
    rw [Nat.factorization_prod hδ0, Finsupp.finsetSum_apply]
  rw [mem_range] at hj0
  have hδ : ∏ j ∈ (range d).erase j0, ((j0 - j) + (j - j0)) =
      j0.factorial * (d - 1 - j0).factorial := by
    have := prod_dist j0 (d - 1 - j0)
    rwa [show j0 + 1 + (d - 1 - j0) = d by omega] at this
  have hdv : j0.factorial * (d - 1 - j0).factorial ∣ (d - 1).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial (by omega)
  have hV : (j0.factorial * (d - 1 - j0).factorial).factorization p ≤
      (d - 1).factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (by positivity) (Nat.factorial_ne_zero _)).mpr hdv p
  have hsumle := sum_le_sum hle
  rw [hprod, hδ] at hsumle
  refine ⟨p, hp, hp2, hp2d, r, hrd, j0, hj0, (Nat.mod_modEq n p).symm, ?_⟩
  have hfac : (d - 1).factorial.factorization p ≤ (2 * d).factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial (by omega)) p
  have he : 1 + ((2 * d).factorial.factorization p - (d - 1).factorial.factorization p) ≤
      (2 * n - (2 * j0 + 1)).factorization p := by omega
  have hdvd := (pow_dvd_pow p he).trans (Nat.ordProj_dvd (2 * n - (2 * j0 + 1)) p)
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm

end A8E727

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R1.H1 := by
  intro d n hd hn hw hbad
  exact A8E727.solution_aux d n hd hn hw hbad
