import OMAReductions.R_Erdos396_erdos_396_R39
import Mathlib

namespace A5E396R39

open Finset

lemma S_ne_zero (k m : ℕ) :
    (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun p hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero)

lemma prime_dvd_S {k m q : ℕ} (hq : q.Prime)
    (h : q ∣ ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p) : q ≤ k := by
  obtain ⟨p, hp, hdvd⟩ := (Prime.dvd_finset_prod_iff hq.prime _).1 h
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have := (Nat.prime_dvd_prime_iff_eq hq hp.2).1 (hq.dvd_of_dvd_pow hdvd)
  omega

lemma S_fact (k m q : ℕ) :
    (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p).factorization q =
      if q ∈ (Finset.range (k + 1)).filter Nat.Prime then m.factorization q else 0 := by
  rw [Nat.factorization_prod (S := (Finset.range (k + 1)).filter Nat.Prime)
      (g := fun p => p ^ m.factorization p)
      (fun p hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero),
    Finset.sum_apply']
  have : ∀ p ∈ (Finset.range (k + 1)).filter Nat.Prime,
      (p ^ m.factorization p).factorization q = if p = q then m.factorization p else 0 := by
    intro p hp
    rw [Nat.Prime.factorization_pow (Finset.mem_filter.1 hp).2, Finsupp.single_apply]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']

lemma S_dvd (k m : ℕ) (hm : m ≠ 0) :
    (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p) ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (S_ne_zero k m) hm, Finsupp.le_def]
  intro q
  rw [S_fact]
  split_ifs <;> simp

lemma rough (k m : ℕ) (hm : m ≠ 0) (q : ℕ) (hq : q.Prime) (hqk : q ≤ k) :
    ¬ q ∣ m / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p) := by
  intro hdvd
  have hS := S_dvd k m hm
  have hSpos : 0 < ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p :=
    Nat.pos_of_ne_zero (S_ne_zero k m)
  have hne : m / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hS) hSpos).ne'
  have h1 := Nat.factorization_div hS
  have h2 : (m / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime,
      p ^ m.factorization p)).factorization q = 0 := by
    rw [h1, Finsupp.tsub_apply, S_fact,
      if_pos (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hq⟩)]
    simp
  have h3 := hq.factorization_pos_of_dvd hne hdvd
  omega

lemma prod_dvd_of_pairwise (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ)
    (hco : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) (hd : ∀ i ∈ s, f i ∣ c) :
    ∏ i ∈ s, f i ∣ c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.prod_right (fun j hj => hco a (mem_insert_self _ _) j
        (mem_insert_of_mem hj) (by rintro rfl; exact ha hj))
    · exact hd a (mem_insert_self _ _)
    · exact ih (fun i hi j hj hij => hco i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
        (fun i hi => hd i (mem_insert_of_mem hi))

end A5E396R39

open A5E396R39 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R39.H1 := by
  intro k n hkn
  dsimp only
  have hm : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  have hcop : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
      Nat.Coprime
        ((n - i) / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n - i).factorization p))
        ((n - j) / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime,
          p ^ (n - j).factorization p)) := by
    intro i hi j hj hij
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    have hqk : k < q := by
      by_contra hc
      exact rough k (n - i) (hm i hi) q hq (by omega) h1
    have d1 : q ∣ n - i := h1.trans (Nat.div_dvd_of_dvd (S_dvd k (n - i) (hm i hi)))
    have d2 : q ∣ n - j := h2.trans (Nat.div_dvd_of_dvd (S_dvd k (n - j) (hm j hj)))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have d3 := Nat.dvd_sub d1 d2
      have e : n - i - (n - j) = j - i := by omega
      rw [e] at d3
      have := Nat.le_of_dvd (by omega) d3
      omega
    · have d3 := Nat.dvd_sub d2 d1
      have e : n - j - (n - i) = i - j := by omega
      rw [e] at d3
      have := Nat.le_of_dvd (by omega) d3
      omega
  refine ⟨fun i hi => ⟨S_dvd k (n - i) (hm i hi), fun q hq hqk => rough k (n - i) (hm i hi) q hq hqk⟩,
    hcop, ?_⟩
  have hdesc : n.descFactorial (k + 1) =
      (∏ i ∈ Finset.range (k + 1), ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime,
        p ^ (n - i).factorization p) *
      ∏ i ∈ Finset.range (k + 1), ((n - i) / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime,
        p ^ (n - i).factorization p)) := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact (Nat.mul_div_cancel' (S_dvd k (n - i) (hm i hi))).symm
  constructor
  · intro h
    refine ⟨(Dvd.intro _ hdesc.symm).trans h, fun i hi => ?_⟩
    refine (Nat.div_dvd_of_dvd (S_dvd k (n - i) (hm i hi))).trans ?_
    refine (Finset.dvd_prod_of_mem (fun i => n - i) hi).trans ?_
    rw [← Nat.descFactorial_eq_prod_range]
    exact h
  · rintro ⟨hS, hR⟩
    rw [hdesc]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hS
      (prod_dvd_of_pairwise _ _ _ hcop hR)
    apply Nat.Coprime.prod_left
    intro i hi
    apply Nat.Coprime.prod_right
    intro j hj
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    have hqk := prime_dvd_S hq h1
    exact rough k (n - j) (hm j hj) q hq hqk h2
