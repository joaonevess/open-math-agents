import OMAStatements.S_mo_369751

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  have hUp : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hU hp)
  have hVp : ∀ p ∈ V, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hV hp)
  have hU' : (∏ p ∈ U ∩ V, p) * (∏ p ∈ U \ V, p) = ∏ p ∈ U, p :=
    Finset.prod_inter_mul_prod_sdiff U V (fun p => p)
  have hV' : (∏ p ∈ U ∩ V, p) * (∏ p ∈ V \ U, p) = ∏ p ∈ V, p := by
    rw [Finset.inter_comm]
    exact Finset.prod_inter_mul_prod_sdiff V U (fun p => p)
  have hcop : Nat.Coprime (∏ p ∈ U \ V, p) (∏ p ∈ V \ U, p) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Finset.mem_sdiff] at hp hq
    have hne : p ≠ q := by
      rintro rfl
      exact hp.2 hq.1
    exact (Nat.coprime_primes (hUp p hp.1) (hVp q hq.1)).mpr hne
  have hpos : 0 < ∏ p ∈ U ∩ V, p := by
    apply Finset.prod_pos
    intro p hp
    exact (hUp p (Finset.mem_inter.mp hp).1).pos
  have hg : Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) = ∏ p ∈ U ∩ V, p := by
    rw [← hU', ← hV', Nat.gcd_mul_left, hcop, mul_one]
  have hsd : ∏ p ∈ symmDiff U V, p = (∏ p ∈ U \ V, p) * (∏ p ∈ V \ U, p) := by
    have : symmDiff U V = (U \ V) ∪ (V \ U) := by
      ext p; simp [Finset.mem_symmDiff]
    rw [this, Finset.prod_union]
    rw [Finset.disjoint_left]
    intro p hp hq
    rw [Finset.mem_sdiff] at hp hq
    exact hp.2 hq.1
  refine ⟨?_, hg.symm⟩
  rw [hg, hsd]
  rw [← hU', ← hV']
  have : (∏ p ∈ U ∩ V, p) * (∏ p ∈ U \ V, p) * ((∏ p ∈ U ∩ V, p) * ∏ p ∈ V \ U, p) =
      (∏ p ∈ U ∩ V, p) ^ 2 * ((∏ p ∈ U \ V, p) * ∏ p ∈ V \ U, p) := by ring
  rw [this, Nat.mul_div_cancel_left _ (pow_pos hpos 2)]
