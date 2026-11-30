import OMAReductions.R_oeis_a360659_R1

namespace A9S360659
open OMA.S_oeis_a360659

lemma val_eq_prod (s : ℕ → ℤ) (k : ℕ) : val s k = k.factorization.prod (fun p e => s p ^ e) := by
  unfold val Finsupp.prod
  rw [Nat.support_factorization]

lemma val_mul (s : ℕ → ℤ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    val s (a * b) = val s a * val s b := by
  rw [val_eq_prod, val_eq_prod, val_eq_prod, Nat.factorization_mul ha hb,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma val_prime (s : ℕ → ℤ) {p : ℕ} (hp : p.Prime) : val s p = s p := by
  unfold val
  rw [hp.primeFactors, Finset.prod_singleton, hp.factorization_self, pow_one]

lemma val_one (s : ℕ → ℤ) : val s 1 = 1 := by simp [val]

lemma val_list (s : ℕ → ℤ) (k : ℕ) (hk : k ≠ 0) :
    val s k = (k.primeFactorsList.map s).prod := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases (by omega : k = 1 ∨ 2 ≤ k) with h | h
    · subst h
      simp [val_one]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [Nat.primeFactorsList_add_two]
      have hm := Nat.minFac_prime (show j + 2 ≠ 1 by omega)
      have hd := Nat.minFac_dvd (j + 2)
      have hq : (j + 2) / (j + 2).minFac ≠ 0 :=
        (Nat.div_pos (Nat.minFac_le (by omega)) hm.pos).ne'
      have e : val s (j + 2) = val s ((j + 2).minFac * ((j + 2) / (j + 2).minFac)) := by
        rw [Nat.mul_div_cancel' hd]
      rw [e, val_mul s hm.ne_zero hq, val_prime s hm,
        ih _ (Nat.div_lt_self (by omega) hm.one_lt) hq]
      simp

def sgn1 (P : ℕ) : ℕ → ℤ := fun p => if p = P then 1 else -1

lemma sgn1_adm (P : ℕ) : ∀ p : ℕ, p.Prime → sgn1 P p = 1 ∨ sgn1 P p = -1 := by
  intro p _
  unfold sgn1
  split_ifs <;> simp

lemma val_sgn1_ndvd {P k : ℕ} (hk : ¬ P ∣ k) : val (sgn1 P) k = val (fun _ => -1) k := by
  unfold val
  apply Finset.prod_congr rfl
  intro p hp
  have hne : p ≠ P := by
    rintro rfl
    exact hk (Nat.dvd_of_mem_primeFactors hp)
  simp [sgn1, hne]

lemma filt_eq (n P : ℕ) (hP : 0 < P) :
    (Finset.Icc 1 n).filter (fun k => P ∣ k) = (Finset.Icc 1 (n / P)).image (fun j => P * j) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, j, rfl⟩
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        simp at h1
      · exact h
    · rw [Nat.le_div_iff_mul_le hP, mul_comm]
      exact h2
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right P j⟩
    · nlinarith
    · have := (Nat.le_div_iff_mul_le hP).mp h2
      rw [mul_comm]
      exact this

lemma S_split (s : ℕ → ℤ) (n P : ℕ) (hP : 0 < P) :
    S s n = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ P ∣ k), val s k +
      ∑ j ∈ Finset.Icc 1 (n / P), val s (P * j) := by
  unfold S
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => P ∣ k), add_comm]
  congr 1
  rw [filt_eq n P hP, Finset.sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hP h

lemma sgn1_formula {n P : ℕ} (hP : P.Prime) (hPP : n < P * P) :
    S (sgn1 P) n = S (fun _ => -1) n + 2 * S (fun _ => -1) (n / P) := by
  rw [S_split (sgn1 P) n P hP.pos, S_split (fun _ => -1) n P hP.pos]
  have e1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ P ∣ k), val (sgn1 P) k =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ P ∣ k), val (fun _ => -1) k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact val_sgn1_ndvd (Finset.mem_filter.mp hk).2
  have hlt : n / P < P := (Nat.div_lt_iff_lt_mul hP.pos).mpr hPP
  have e2 : ∀ j ∈ Finset.Icc 1 (n / P), val (sgn1 P) (P * j) = val (fun _ => -1) j ∧
      val (fun _ => -1) (P * j) = - val (fun _ => -1) j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hnd : ¬ P ∣ j := fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega
    have hj0 : j ≠ 0 := by omega
    rw [val_mul _ hP.ne_zero hj0, val_mul _ hP.ne_zero hj0, val_prime _ hP, val_prime _ hP,
      val_sgn1_ndvd hnd]
    simp [sgn1]
  have e3 : ∑ j ∈ Finset.Icc 1 (n / P), val (sgn1 P) (P * j) =
      ∑ j ∈ Finset.Icc 1 (n / P), val (fun _ => -1) j :=
    Finset.sum_congr rfl (fun j hj => (e2 j hj).1)
  have e4 : ∑ j ∈ Finset.Icc 1 (n / P), val (fun _ => (-1 : ℤ)) (P * j) =
      ∑ j ∈ Finset.Icc 1 (n / P), - val (fun _ => -1) j :=
    Finset.sum_congr rfl (fun j hj => (e2 j hj).2)
  rw [e1, e3, e4, Finset.sum_neg_distrib]
  unfold S
  ring

lemma bdd (n : ℕ) : BddBelow
    {v : ℤ | ∃ s : ℕ → ℤ, (∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) ∧ S s n = v} := by
  refine ⟨-(n : ℤ), ?_⟩
  rintro v ⟨s, hs, rfl⟩
  have h1 : ∀ k ∈ Finset.Icc 1 n, (-1 : ℤ) ≤ val s k := by
    intro k _
    have habs : |val s k| = 1 := by
      unfold val
      rw [Finset.abs_prod]
      apply Finset.prod_eq_one
      intro p hp
      rw [abs_pow]
      rcases hs p (Nat.prime_of_mem_primeFactors hp) with h | h <;> simp [h]
    have := neg_abs_le (val s k)
    linarith
  have h2 := Finset.sum_le_sum h1
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_neg,
    mul_one] at h2
  unfold S
  linarith

lemma key (n : ℕ) (s : ℕ → ℤ) (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1)
    (h : S s n < S (fun _ => -1) n) : a n < S (fun _ => -1) n := by
  unfold a
  exact lt_of_le_of_lt (csInf_le (bdd n) ⟨s, hs, rfl⟩) h

lemma S_list (s : ℕ → ℤ) (n : ℕ) :
    S s n = ∑ k ∈ Finset.Icc 1 n, ((k.primeFactorsList).map s).prod := by
  unfold S
  apply Finset.sum_congr rfl
  intro k hk
  exact val_list s k (by rw [Finset.mem_Icc] at hk; omega)

lemma good_all : ∀ m ∈ Finset.Icc 3 95, m ∉ ({4, 6, 10, 16, 26, 40} : Finset ℕ) →
    (∑ k ∈ Finset.Icc 1 m, ((k.primeFactorsList).map (fun _ => (-1 : ℤ))).prod) < 0 := by
  decide +kernel

lemma good (m : ℕ) (h3 : 3 ≤ m) (h95 : m ≤ 95) (h4 : m ≠ 4) (h6 : m ≠ 6) (h10 : m ≠ 10)
    (h16 : m ≠ 16) (h26 : m ≠ 26) (h40 : m ≠ 40) : S (fun _ => -1) m < 0 := by
  rw [S_list]
  exact good_all m (by simp; omega) (by simp; omega)

lemma exists_P (n : ℕ) (hn : 20 < n) (hb : ¬ (28 ≤ n ∧ n ≤ 32)) :
    ∃ P, P.Prime ∧ n < P * P ∧ 3 ≤ n / P ∧ n / P ≤ 95 ∧ n / P ≠ 4 ∧ n / P ≠ 6 ∧
      n / P ≠ 10 ∧ n / P ≠ 16 ∧ n / P ≠ 26 ∧ n / P ≠ 40 := by
  by_cases hbig : 9216 ≤ n
  · obtain ⟨P, hP, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 96) (by omega)
    have hlo : 48 ≤ n / P := by
      rw [Nat.le_div_iff_mul_le hP.pos]
      omega
    have hhi : n / P < 96 := by
      rw [Nat.div_lt_iff_lt_mul hP.pos]
      omega
    have h96 : 96 ≤ P := by omega
    refine ⟨P, hP, ?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
    calc n < 96 * P := by omega
      _ ≤ P * P := Nat.mul_le_mul_right P h96
  · rcases (by omega : (21 ≤ n ∧ n ≤ 27) ∨ (33 ≤ n ∧ n ≤ 43) ∨ (44 ≤ n ∧ n ≤ 51) ∨ (52 ≤ n ∧ n ≤ 67) ∨ (68 ≤ n ∧ n ≤ 77) ∨ (78 ≤ n ∧ n ≤ 109) ∨ (110 ≤ n ∧ n ≤ 129) ∨ (130 ≤ n ∧ n ≤ 171) ∨ (172 ≤ n ∧ n ≤ 229) ∨ (230 ≤ n ∧ n ≤ 309) ∨ (310 ≤ n ∧ n ≤ 429) ∨ (430 ≤ n ∧ n ≤ 609) ∨ (610 ≤ n ∧ n ≤ 847) ∨ (848 ≤ n ∧ n ≤ 1221) ∨ (1222 ≤ n ∧ n ≤ 1845) ∨ (1846 ≤ n ∧ n ≤ 2781) ∨ (2782 ≤ n ∧ n ≤ 4488) ∨ (4489 ≤ n ∧ n ≤ 9215)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨7, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨11, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨13, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨17, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨13, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨11, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨13, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨43, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨23, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨31, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨43, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨61, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨53, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨47, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨71, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨107, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨67, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨97, by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end A9S360659

theorem OMA.solution : OMA.R_oeis_a360659_R1.H2 := by
  intro n hn
  by_cases hsmall : 28 ≤ n ∧ n ≤ 32
  · obtain ⟨h1, h2⟩ := hsmall
    apply A9S360659.key n (A9S360659.sgn1 2) (A9S360659.sgn1_adm 2)
    rw [A9S360659.S_list, A9S360659.S_list]
    interval_cases n <;> decide +kernel
  · obtain ⟨P, hP, hPP, h3, h95, h4, h6, h10, h16, h26, h40⟩ := A9S360659.exists_P n hn hsmall
    apply A9S360659.key n (A9S360659.sgn1 P) (A9S360659.sgn1_adm P)
    rw [A9S360659.sgn1_formula hP hPP]
    have := A9S360659.good (n / P) h3 h95 h4 h6 h10 h16 h26 h40
    linarith
