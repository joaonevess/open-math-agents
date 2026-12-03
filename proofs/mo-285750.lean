import OMAStatements.S_mo_285750

namespace ZF

theorem not_square_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : ¬ IsSquare g := by
  rintro ⟨v, hv⟩
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hodd
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have h1 : g ^ t = 1 := by
    rw [hv, ← pow_two, ← pow_mul]
    have h2 : 2 * t = p - 1 := by omega
    rw [h2, ← hcard]
    exact pow_card_eq_one
  have := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at this
  have ht0 : 0 < t := by
    have : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le
      omega
    omega
  have := Nat.le_of_dvd ht0 this
  omega

theorem sign_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    Equiv.Perm.sign (Equiv.mulLeft g) = -1 := by
  have hns := not_square_gen p hp2 g hg
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact hns ⟨1, by simp⟩
  have hz : ∀ (i : ℤ) (x : (ZMod p)ˣ), ((Equiv.mulLeft g) ^ i) x = g ^ i * x := by
    intro i x
    have := congrArg (fun f => f x) (map_zpow (MulAction.toPermHom (ZMod p)ˣ (ZMod p)ˣ) g i)
    simpa using this.symm
  have hcyc : (Equiv.mulLeft g).IsCycle := by
    refine ⟨1, by simpa using hg1, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg y)
    exact ⟨i, by rw [hz]; simpa using hi⟩
  have hsupp : (Equiv.mulLeft g).support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Equiv.Perm.mem_support]
    intro h
    apply hg1
    simpa using h
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hev : Even (p - 1) := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t, by omega⟩
  rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card_units, Even.neg_one_pow hev]

end ZF

theorem OMA.solution : type_of% @OMA.S_mo_285750.main := by
  intro p _ hp2 a ha
  refine ⟨ZMod.gauss_lemma hp2 ha, ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let φ : (ZMod p)ˣ →* ℤˣ := (quadraticChar (ZMod p)).toUnitHom
  let ψ : (ZMod p)ˣ →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom (ZMod p)ˣ (ZMod p)ˣ)
  have hφg : φ g = -1 := by
    apply Units.ext
    show quadraticChar (ZMod p) (g : ZMod p) = -1
    rw [quadraticChar_neg_one_iff_not_isSquare]
    intro hsq
    apply ZF.not_square_gen p hp2 g hg
    obtain ⟨s, hs⟩ := hsq
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    refine ⟨Units.mk0 s hs0, Units.ext ?_⟩
    simpa using hs
  have hmul : ∀ x : (ZMod p)ˣ, ψ x = Equiv.Perm.sign (Equiv.mulLeft x) := by
    intro x
    show Equiv.Perm.sign (MulAction.toPerm x) = _
    congr 1
  have hψg : ψ g = -1 := by
    rw [hmul]
    exact ZF.sign_gen p hp2 g hg
  have hφψ : φ = ψ := by
    ext x
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    rw [map_zpow, map_zpow, hφg, hψg]
  have hL : legendreSym p a = ((φ (Units.mk0 (a : ZMod p) ha) : ℤˣ) : ℤ) := by
    simp [φ, legendreSym]
  rw [hL, hφψ, hmul]
