import OMAStatements.S_mo_316434

namespace ZetaAux
open OMA.S_mo_316434
open Pointwise

variable {G : Type} [Group G] [DecidableEq G]

def S (a : G) (n : ℕ) : Finset G := (Finset.range n).image (fun k => a ^ k)

lemma S_card (a : G) (n : ℕ) (h : ∀ i < n, ∀ j < n, a ^ i = a ^ j → i = j) :
    (S a n).card = n := by
  unfold S
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact h i (by simpa using hi) j (by simpa using hj) hij

lemma S_mul (a : G) (p m : ℕ) : S a p * S (a ^ p) m = S a (p * m) := by
  ext x
  simp only [S, Finset.mem_mul, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, z, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨i + p * j, ?_, ?_⟩
    · have : p * (j + 1) ≤ p * m := Nat.mul_le_mul_left p hj
      nlinarith
    · rw [pow_add, pow_mul]
  · rintro ⟨k, hk, rfl⟩
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; simp at hk
      · exact h
    refine ⟨a ^ (k % p), ⟨k % p, Nat.mod_lt _ hp, rfl⟩, (a ^ p) ^ (k / p),
      ⟨k / p, ?_, rfl⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hp]
      linarith
    · rw [← pow_mul, ← pow_add, Nat.mod_add_div]

lemma exists_list : ∀ n : ℕ, ∀ a : G, 1 ≤ n → (∀ i < n, ∀ j < n, a ^ i = a ^ j → i = j) →
    ∃ L : List (Finset G), (∀ B ∈ L, IsCyclicSet B ∧ B.card.Prime ∧ B ⊆ S a n) ∧
      L.prod = S a n ∧ n = (L.map Finset.card).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn hinj
    by_cases h1 : n = 1
    · subst h1
      refine ⟨[], by simp, ?_, by simp⟩
      simp [S, Finset.singleton_one]
    · obtain ⟨p, hp, hpd⟩ : ∃ p, p.Prime ∧ p ∣ n := ⟨n.minFac, Nat.minFac_prime h1, Nat.minFac_dvd n⟩
      obtain ⟨m, hm⟩ := hpd
      have hp2 := hp.two_le
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hm; omega
        · exact h
      have hmn : m < n := by nlinarith
      have hpn : p ≤ n := by nlinarith
      have hinjp : ∀ i < p, ∀ j < p, a ^ i = a ^ j → i = j :=
        fun i hi j hj h => hinj i (by omega) j (by omega) h
      have hinjm : ∀ i < m, ∀ j < m, (a ^ p) ^ i = (a ^ p) ^ j → i = j := by
        intro i hi j hj h
        rw [← pow_mul, ← pow_mul] at h
        have hi' : p * i < n := by nlinarith
        have hj' : p * j < n := by nlinarith
        have := hinj (p * i) hi' (p * j) hj' h
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      obtain ⟨L', hL1, hL2, hL3⟩ := ih m hmn (a ^ p) hm1 hinjm
      subst hm
      have hsub1 : S a p ⊆ S a (p * m) := by
        apply Finset.image_subset_image
        apply Finset.range_subset_range.2
        exact hpn
      have hsub2 : S (a ^ p) m ⊆ S a (p * m) := by
        intro x hx
        simp only [S, Finset.mem_image, Finset.mem_range] at hx ⊢
        obtain ⟨j, hj, rfl⟩ := hx
        refine ⟨p * j, ?_, by rw [pow_mul]⟩
        have : p * (j + 1) ≤ p * m := Nat.mul_le_mul_left p hj
        nlinarith
      have hcp : (S a p).card = p := S_card a p hinjp
      refine ⟨S a p :: L', ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.1 hB with rfl | hB
        · refine ⟨⟨a, ?_, ?_⟩, by rw [hcp]; exact hp, hsub1⟩
          · simp only [S, Finset.mem_image, Finset.mem_range]
            exact ⟨1, by omega, pow_one a⟩
          · show S a p = (Finset.range (S a p).card).image fun k => a ^ k
            rw [hcp]
            rfl
        · obtain ⟨c1, c2, c3⟩ := hL1 B hB
          exact ⟨c1, c2, c3.trans hsub2⟩
      · rw [List.prod_cons, hL2, S_mul]
      · rw [List.map_cons, List.prod_cons, hcp, ← hL3]

end ZetaAux

open OMA.S_mo_316434 in
theorem OMA.solution : type_of% @OMA.S_mo_316434.main := by
  intro G _ _ A hA
  obtain ⟨a, ha, hAeq⟩ := hA
  have hn : 1 ≤ A.card := Finset.card_pos.2 ⟨a, ha⟩
  have hSA : ZetaAux.S a A.card = A := hAeq.symm
  have hcard : (ZetaAux.S a A.card).card = A.card := by rw [hSA]
  have hinj : ∀ i < A.card, ∀ j < A.card, a ^ i = a ^ j → i = j := by
    have h := Finset.card_image_iff.1
      (show ((Finset.range A.card).image fun k => a ^ k).card = (Finset.range A.card).card by
        rw [Finset.card_range]; exact hcard)
    intro i hi j hj hij
    exact h (by simpa using hi) (by simpa using hj) hij
  obtain ⟨L, h1, h2, h3⟩ := ZetaAux.exists_list A.card a hn hinj
  rw [hSA] at h1 h2
  exact ⟨L, h1, h2, h3⟩
