import OMAReductions.R_oeis_a393131_R1

namespace A8A393131

open OMA.S_oeis_a393131

lemma chi_eq (p r : ℕ) [Fact p.Prime] (hpr : ¬ p ∣ r) :
    (if (List.range p).any (fun x => (x * x) % p == r % p) then (1 : ℤ) else -1) =
      legendreSym p r := by
  have hr0 : ((r : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hpr
  by_cases h : (List.range p).any (fun x => (x * x) % p == r % p) = true
  · rw [if_pos h, eq_comm, legendreSym.eq_one_iff (p := p) hr0]
    obtain ⟨x, -, hx⟩ := List.any_eq_true.mp h
    rw [beq_iff_eq] at hx
    refine ⟨(x : ZMod p), ?_⟩
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
    exact hx.symm
  · rw [if_neg h, eq_comm, legendreSym.eq_neg_one_iff (p := p)]
    rintro ⟨y, hy⟩
    apply h
    rw [List.any_eq_true]
    refine ⟨y.val, List.mem_range.mpr (ZMod.val_lt y), ?_⟩
    rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_val,
      ZMod.cast_id', id]
    rw [Int.cast_natCast] at hy
    exact hy.symm

lemma jac_eq (r m : ℕ) (hrm : Nat.Coprime r m) : jacobiOfUnit r m = jacobiSym r m := by
  unfold jacobiOfUnit jacobiSym
  have key : ∀ (L : List ℕ) (H : ∀ p ∈ L, p.Prime), (∀ p ∈ L, p ∣ m) →
      (L.map (fun p => if (List.range p).any (fun x => (x * x) % p == r % p)
        then (1 : ℤ) else -1)).prod =
      (L.pmap (fun p pp => @legendreSym p ⟨pp⟩ r) H).prod := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons p L ih =>
      intro H hd
      simp only [List.map_cons, List.pmap, List.prod_cons]
      have hp : p.Prime := H p List.mem_cons_self
      have : Fact p.Prime := ⟨hp⟩
      have hpr : ¬ p ∣ r := by
        intro h
        have h1 := Nat.dvd_gcd h (hd p List.mem_cons_self)
        rw [Nat.Coprime.gcd_eq_one hrm, Nat.dvd_one] at h1
        exact hp.one_lt.ne' h1
      rw [chi_eq p r hpr, ih (fun q hq ↦ H q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hd q (List.mem_cons_of_mem _ hq))]
  exact key _ _ (fun p hp ↦ Nat.dvd_of_mem_primeFactorsList hp)

lemma pow_mod (n : ℕ) (hsq : Squarefree (2 * n + 1))
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n) (hn : 1 ≤ n)
    (r : ℕ) (hr : Nat.Coprime r (2 * n + 1)) :
    (Int.ofNat r ^ n) % ((2 * n + 1 : ℕ) : ℤ) = 1 := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hr
    omega
  have hge : 1 ≤ r ^ n := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hr0)
  have hdvd : 2 * n + 1 ∣ r ^ n - 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpm := Nat.dvd_of_mem_primeFactors hp
      have hcop : Nat.Coprime r p := Nat.Coprime.coprime_dvd_right hpm hr
      have h1 : r ^ (p - 1) ≡ 1 [MOD p] := by
        have := Nat.ModEq.pow_totient hcop
        rwa [Nat.totient_prime hpp] at this
      obtain ⟨t, ht⟩ := hdiv p hpp hpm
      have h2 : r ^ n ≡ 1 [MOD p] := by
        rw [ht, pow_mul]
        simpa using h1.pow t
      exact (Nat.modEq_iff_dvd' hge).mp h2.symm
  have hmod : r ^ n % (2 * n + 1) = 1 := by
    have h := (Nat.modEq_iff_dvd' hge).mpr hdvd
    unfold Nat.ModEq at h
    rw [Nat.one_mod_eq_one.mpr (by omega)] at h
    exact h.symm
  rw [Int.ofNat_eq_natCast, ← Nat.cast_pow, ← Int.natCast_mod, hmod]
  rfl

lemma coprime_mod (a m : ℕ) : Nat.Coprime (a % m) m ↔ Nat.Coprime a m := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec m a, Nat.gcd_comm]

lemma exists_neg (m : ℕ) (hsq : Squarefree m) (hodd : m % 2 = 1) (hm3 : 3 ≤ m) :
    ∃ s, s < m ∧ Nat.Coprime s m ∧ jacobiSym s m = -1 := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m', rfl⟩ := hpm
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hm' : m' ≠ 0 := by
    rintro rfl
    omega
  have hcop : Nat.Coprime p m' := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have h2 : p * p ∣ p * m' := Nat.mul_dvd_mul_left p h
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p h2))
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop c.val 1
  set s := k % (p * m') with hs
  have hs1 : s ≡ c.val [MOD p] := ((Nat.mod_modEq k (p * m')).of_mul_right m').trans hk1
  have hs2 : s ≡ 1 [MOD m'] := ((Nat.mod_modEq k (p * m')).of_mul_left p).trans hk2
  have hJp : jacobiSym s p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff (p := p)]
    have : ((s : ℤ) : ZMod p) = c := by
      rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs1, ZMod.natCast_zmod_val]
    rw [this]
    exact hc
  have hJm : jacobiSym s m' = 1 := by
    rw [← jacobiSym.one_left m']
    apply jacobiSym.mod_left'
    have : s % m' = 1 % m' := hs2
    exact_mod_cast this
  have hJ : jacobiSym s (p * m') = -1 := by
    rw [jacobiSym.mul_right' _ hp.ne_zero hm', hJp, hJm]
    norm_num
  refine ⟨s, Nat.mod_lt _ (by omega), ?_, hJ⟩
  have h0 : jacobiSym s (p * m') ≠ 0 := by rw [hJ]; norm_num
  have : NeZero (p * m') := ⟨by omega⟩
  rw [Ne, jacobiSym.eq_zero_iff_not_coprime, not_not, Int.gcd_natCast_natCast] at h0
  exact h0

theorem h1 : ∀ n : ℕ, 1 ≤ n → Squarefree (2 * n + 1) →
    ¬ (2 * n + 1).Prime → (∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n) →
    a n = 2 := by
  intro n hn hsq _ hdiv
  have hm3 : 3 ≤ 2 * n + 1 := by omega
  set U := (Finset.range (2 * n + 1)).filter (fun r => Nat.Coprime r (2 * n + 1)) with hU
  have ha : a n = U.card / (U.filter (fun r =>
      (Int.ofNat r ^ n) % ((2 * n + 1 : ℕ) : ℤ) =
        jacobiOfUnit r (2 * n + 1) % ((2 * n + 1 : ℕ) : ℤ))).card := rfl
  have e1 : (1 : ℤ) % ((2 * n + 1 : ℕ) : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
  have e2 : (-1 : ℤ) % ((2 * n + 1 : ℕ) : ℤ) = ((2 * n + 1 : ℕ) : ℤ) - 1 := by
    have h : (-1 : ℤ) % ((2 * n + 1 : ℕ) : ℤ) =
        (-1 + 1 * ((2 * n + 1 : ℕ) : ℤ)) % ((2 * n + 1 : ℕ) : ℤ) := by
      rw [Int.add_mul_emod_self_right]
    rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  have hJ : ∀ r, Nat.Coprime r (2 * n + 1) →
      jacobiOfUnit r (2 * n + 1) = 1 ∨ jacobiOfUnit r (2 * n + 1) = -1 := by
    intro r hr
    rw [jac_eq r _ hr]
    exact jacobiSym.eq_one_or_neg_one (by rw [Int.gcd_natCast_natCast]; exact hr)
  have hpass : U.filter (fun r =>
      (Int.ofNat r ^ n) % ((2 * n + 1 : ℕ) : ℤ) =
        jacobiOfUnit r (2 * n + 1) % ((2 * n + 1 : ℕ) : ℤ)) =
      U.filter (fun r => jacobiOfUnit r (2 * n + 1) = 1) := by
    apply Finset.filter_congr
    intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    rw [pow_mod n hsq hdiv hn r hr']
    rcases hJ r hr' with h | h <;> rw [h]
    · rw [e1]
    · rw [e2]
      constructor
      · intro h3
        omega
      · intro h3
        norm_num at h3
  obtain ⟨s, hsm, hsc, hsJ⟩ := exists_neg (2 * n + 1) hsq (by omega) hm3
  set U1 := U.filter (fun r => jacobiOfUnit r (2 * n + 1) = 1) with hU1
  set U2 := U.filter (fun r => ¬ jacobiOfUnit r (2 * n + 1) = 1) with hU2
  have hsplit : U1.card + U2.card = U.card := Finset.card_filter_add_card_filter_not _
  have hmul : ∀ r ∈ U, (r * s) % (2 * n + 1) ∈ U ∧
      jacobiOfUnit ((r * s) % (2 * n + 1)) (2 * n + 1) = - jacobiOfUnit r (2 * n + 1) := by
    intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    have hc : Nat.Coprime ((r * s) % (2 * n + 1)) (2 * n + 1) :=
      (coprime_mod _ _).mpr (Nat.Coprime.mul_left hr' hsc)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hc⟩, ?_⟩
    rw [jac_eq _ _ hc, jac_eq _ _ hr']
    have : jacobiSym (((r * s) % (2 * n + 1) : ℕ) : ℤ) (2 * n + 1) =
        jacobiSym ((r : ℤ) * (s : ℤ)) (2 * n + 1) := by
      apply jacobiSym.mod_left'
      push_cast
      exact Int.emod_emod_of_dvd _ (dvd_refl _)
    rw [this, jacobiSym.mul_left, hsJ]
    ring
  have hinj : Set.InjOn (fun r => (r * s) % (2 * n + 1)) (U : Set ℕ) := by
    intro r1 h1 r2 h2 heq
    have h1' := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have h2' := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
    have hmod : r1 * s ≡ r2 * s [MOD 2 * n + 1] := heq
    have hg : Nat.gcd (2 * n + 1) s = 1 := by
      rw [Nat.gcd_comm]
      exact hsc
    exact (Nat.ModEq.cancel_right_of_coprime hg hmod).eq_of_lt_of_lt h1' h2'
  have hle1 : U1.card ≤ U2.card := by
    apply Finset.card_le_card_of_injOn (fun r => (r * s) % (2 * n + 1))
    · intro r hr
      have hr' := (Finset.mem_filter.mp hr)
      obtain ⟨hm, hj⟩ := hmul r hr'.1
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      rw [hj, hr'.2]
      norm_num
    · exact hinj.mono (fun x hx ↦ (Finset.mem_filter.mp hx).1)
  have hle2 : U2.card ≤ U1.card := by
    apply Finset.card_le_card_of_injOn (fun r => (r * s) % (2 * n + 1))
    · intro r hr
      have hr' := (Finset.mem_filter.mp hr)
      obtain ⟨hm, hj⟩ := hmul r hr'.1
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      rcases hJ r (Finset.mem_filter.mp hr'.1).2 with h | h
      · exact absurd h hr'.2
      · rw [hj, h]
        norm_num
    · exact hinj.mono (fun x hx ↦ (Finset.mem_filter.mp hx).1)
  have hone : 1 ∈ U1 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left _⟩, ?_⟩
    rw [jac_eq _ _ (Nat.coprime_one_left _)]
    exact_mod_cast jacobiSym.one_left (2 * n + 1)
  have hpos : 0 < U1.card := Finset.card_pos.mpr ⟨1, hone⟩
  rw [ha, hpass, ← hsplit, show U1.card + U2.card = 2 * U1.card by omega]
  exact Nat.mul_div_cancel _ hpos

end A8A393131

theorem OMA.solution : OMA.R_oeis_a393131_R1.H1 := A8A393131.h1
