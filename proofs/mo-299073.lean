import OMAStatements.S_mo_299073

namespace ZetaAux
open OMA.S_mo_299073

theorem cop (m y : ℕ) (hm : 1 < m) : Nat.Coprime m (primorial y) ↔ y < m.minFac := by
  have hmp : (m.minFac).Prime := Nat.minFac_prime (by omega)
  constructor
  · intro hc
    by_contra hle
    have hle := not_lt.1 hle
    have hd : m.minFac ∣ primorial y := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hmp⟩
    have := Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd m) hd
    exact hmp.one_lt.ne' this
  · intro hy
    apply Nat.coprime_of_dvd
    intro k hk hkm hkp
    have hk2 : m.minFac ≤ k := Nat.minFac_le_of_dvd hk.two_le hkm
    unfold primorial at hkp
    obtain ⟨q, hq, hkq⟩ := (Prime.dvd_finsetProd_iff hk.prime _).1 hkp
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    have : k = q := (Nat.prime_dvd_prime_iff_eq hk hq.2).1 hkq
    omega

theorem part1 (a : ℕ → ℕ) (x y : ℕ) :
    (surviving a x y).card =
      ∑ p ∈ Finset.Ioc y ((Finset.Icc 1 x).sup a),
        ((Finset.Icc 1 x).filter (fun n => 1 < a n ∧ (a n).minFac = p)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun n => (a n).minFac)
    (t := Finset.Ioc y ((Finset.Icc 1 x).sup a))]
  · apply Finset.sum_congr rfl
    intro p hp
    congr 1
    ext n
    simp only [surviving, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    constructor
    · rintro ⟨⟨h1, h3, _⟩, h4⟩
      exact ⟨h1, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, h3, (cop _ _ h3).2 (by omega)⟩, h4⟩
  · intro n hn
    rw [Finset.mem_coe] at hn ⊢
    unfold surviving at hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_Ioc]
    obtain ⟨h1, h3, h4⟩ := hn
    refine ⟨(cop _ _ h3).1 h4, ?_⟩
    have h5 : (a n).minFac ≤ a n := Nat.minFac_le (by omega)
    have h6 : a n ≤ (Finset.Icc 1 x).sup a := Finset.le_sup (f := a) (Finset.mem_Icc.2 h1)
    omega

theorem part2 (x y : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 x) :
    ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ (∀ N, ∃ n ≥ N, a n = 1) ∧ surviving a x y = S := by
  obtain ⟨p, hp1, hpp⟩ := Nat.exists_infinite_primes (y + 1)
  classical
  refine ⟨fun n => if n ∈ S then p else 1, ?_, ?_, ?_⟩
  · intro n
    by_cases h : n ∈ S
    · simp [h, hpp.pos]
    · simp [h]
  · intro N
    refine ⟨max N (x + 1), le_max_left _ _, ?_⟩
    have : max N (x + 1) ∉ S := by
      intro h
      have := (Finset.mem_Icc.1 (hS h)).2
      have := le_max_right N (x + 1)
      omega
    simp [this]
  · ext n
    simp only [surviving, Finset.mem_filter, Finset.mem_Icc]
    by_cases h : n ∈ S
    · have hn := Finset.mem_Icc.1 (hS h)
      simp only [h, if_true, iff_true]
      refine ⟨hn, hpp.one_lt, (cop _ _ hpp.one_lt).2 ?_⟩
      rw [hpp.minFac_eq]
      omega
    · simp [h]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_299073.main :=
  ⟨ZetaAux.part1, ZetaAux.part2⟩
