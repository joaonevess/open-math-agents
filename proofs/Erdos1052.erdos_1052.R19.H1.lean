import OMAReductions.R_Erdos1052_erdos_1052_R19

namespace A7E1052R19

lemma v2_eq_one (m : ℕ) (hm : m % 4 = 2) : m.factorization 2 = 1 := by
  have h0 : m ≠ 0 := by omega
  have h1 : 1 ≤ m.factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization h0]
    omega
  have h2 : ¬ 2 ≤ m.factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization h0]
    omega
  omega

lemma v2_ge_two (m : ℕ) (hm : m % 4 = 0) (h0 : m ≠ 0) : 2 ≤ m.factorization 2 := by
  rw [← Nat.prime_two.pow_dvd_iff_le_factorization h0]
  omega

lemma pow_mod4_of_one (p e : ℕ) (hp : p % 4 = 1) : p ^ e % 4 = 1 := by
  simp [Nat.pow_mod, hp]

lemma pow_mod4_of_three (p e : ℕ) (hp : p % 4 = 3) :
    p ^ e % 4 = if Even e then 1 else 3 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]
    by_cases he : Even e
    · have : ¬ Even (e + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp [he, this]
    · have : Even (e + 1) := by rw [Nat.even_add_one]; exact he
      simp [he, this]

lemma partA (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    ((1 + p ^ e).factorization 2 = 1 ↔ (p % 4 = 1 ∨ Even e)) ∧
    (2 ≤ (1 + p ^ e).factorization 2 ↔ (p % 4 = 3 ∧ Odd e)) := by
  have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |> fun _ => by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h)
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · have hm : (1 + p ^ e) % 4 = 2 := by
      have := pow_mod4_of_one p e h4
      omega
    rw [v2_eq_one _ hm]
    constructor
    · simp [h4]
    · constructor
      · intro h; omega
      · rintro ⟨h, _⟩; omega
  · have hpe := pow_mod4_of_three p e h4
    by_cases he2 : Even e
    · rw [if_pos he2] at hpe
      have hm : (1 + p ^ e) % 4 = 2 := by omega
      rw [v2_eq_one _ hm]
      constructor
      · simp [he2]
      · constructor
        · intro h; omega
        · rintro ⟨_, h⟩
          exact absurd he2 (Nat.not_even_iff_odd.mpr h)
    · rw [if_neg he2] at hpe
      have hm : (1 + p ^ e) % 4 = 0 := by omega
      have hge := v2_ge_two _ hm (by positivity)
      have hoddE : Odd e := Nat.not_even_iff_odd.mp he2
      constructor
      · constructor
        · intro h; omega
        · rintro (h | h)
          · omega
          · exact absurd h he2
      · exact ⟨fun _ => ⟨h4, hoddE⟩, fun _ => hge⟩

end A7E1052R19

open A7E1052R19 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R19.H1 := by
  refine ⟨fun p e hp hp2 he => partA p e hp hp2 he, ?_⟩
  intro n hn hbal
  intro S_odd Q₄
  have hmem : ∀ p ∈ S_odd, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p := by
    intro p hpS
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
    have hpf : p ∈ n.primeFactors := (Finset.mem_erase.mp hpS).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
    refine ⟨hpp, hp2, ?_⟩
    exact (hpp.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hge1 : ∀ p ∈ S_odd, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hpS
    obtain ⟨hpp, hp2, he⟩ := hmem p hpS
    have := partA p (n.factorization p) hpp hp2 he
    by_cases h : p % 4 = 3 ∧ Odd (n.factorization p)
    · have := this.2.mpr h; omega
    · have := this.1.2 (by
        rcases hpp.eq_two_or_odd with h' | h'
        · exact absurd h' hp2
        · by_cases h3 : p % 4 = 3
          · right
            exact Nat.not_odd_iff_even.mp (fun ho => h ⟨h3, ho⟩)
          · left; omega)
      omega
  have hQge2 : ∀ p ∈ Q₄, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hpQ
    have hpQ' := Finset.mem_filter.mp hpQ
    obtain ⟨hpp, hp2, he⟩ := hmem p hpQ'.1
    exact (partA p (n.factorization p) hpp hp2 he).2.mpr hpQ'.2
  have hnotQ : ∀ p ∈ S_odd, (1 + p ^ n.factorization p).factorization 2 - 1 ≠ 0 →
      p % 4 = 3 ∧ Odd (n.factorization p) := by
    intro p hpS hne
    have hge : 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by omega
    obtain ⟨hpp, hp2, he⟩ := hmem p hpS
    exact (partA p (n.factorization p) hpp hp2 he).2.mp hge
  have hsplit : ∑ p ∈ S_odd, (1 + p ^ n.factorization p).factorization 2 =
      S_odd.card + ∑ p ∈ Q₄, ((1 + p ^ n.factorization p).factorization 2 - 1) := by
    have h1 : ∑ p ∈ Q₄, ((1 + p ^ n.factorization p).factorization 2 - 1) =
        ∑ p ∈ S_odd, ((1 + p ^ n.factorization p).factorization 2 - 1) :=
      Finset.sum_filter_of_ne hnotQ
    rw [h1, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := hge1 p hp
    omega
  have heq : padicValNat 2 n + 1 =
      S_odd.card + ∑ p ∈ Q₄, ((1 + p ^ n.factorization p).factorization 2 - 1) := by
    rw [← hsplit]
    exact hbal
  have hQcard : Q₄.card ≤ ∑ p ∈ Q₄, ((1 + p ^ n.factorization p).factorization 2 - 1) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun p hp => ?_
    have := hQge2 p hp
    omega
  refine ⟨heq, by omega, ?_⟩
  constructor
  · intro hQ
    rw [hQ, Finset.sum_empty] at heq
    omega
  · intro hc
    have hz : Q₄.card = 0 := by omega
    exact Finset.card_eq_zero.mp hz
