import OMAReductions.R_oeis_a185956_R1

namespace A8A185956

theorem h1 : OMA.R_oeis_a185956_R1.H1 := by
  intro B Q _ hQ
  have hMpos : 0 < Q.prod := List.prod_pos (fun s hs => (hQ s hs).pos)
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes (Q.prod + 3)
  have hrM : Nat.Coprime Q.prod r := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hr]
    intro h
    have := Nat.le_of_dvd hMpos h
    omega
  have : NeZero Q.prod := ⟨hMpos.ne'⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  have : NeZero (Q.prod * r) := ⟨(Nat.mul_pos hMpos hr.pos).ne'⟩
  let e := ZMod.chineseRemainder hrM
  let a : ZMod (Q.prod * r) := e.symm (-1, -2)
  have hu : IsUnit a := by
    have : IsUnit ((-1, -2) : ZMod Q.prod × ZMod r) := by
      rw [Prod.isUnit_iff]
      refine ⟨isUnit_one.neg, ?_⟩
      rw [isUnit_iff_ne_zero]
      intro h
      have h2 : ((2 : ℕ) : ZMod r) = 0 := by
        have := neg_eq_zero.mp h
        exact_mod_cast this
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    exact this.map e.symm
  obtain ⟨p, hpB, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (B + r)
  have he : ((p : ℕ) : ZMod Q.prod × ZMod r) = (-1, -2) := by
    rw [← map_natCast e, hpa]
    simp [a]
  have h1 : (p : ZMod Q.prod) = -1 := by
    have := congrArg Prod.fst he
    simpa using this
  have h2 : (p : ZMod r) = -2 := by
    have := congrArg Prod.snd he
    simpa using this
  refine ⟨p, by omega, hp, ?_, ?_⟩
  · intro hpp
    have hdvd : r ∣ p + 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [h2]
      ring
    have := (Nat.prime_dvd_prime_iff_eq hr hpp).mp hdvd
    omega
  · intro s hs hdvd
    have hsM : s ∣ Q.prod := List.dvd_prod hs
    have hsp := hQ s hs
    have : Fact s.Prime := ⟨hsp⟩
    have h1s : (p : ZMod s) = -1 := by
      have := congrArg (ZMod.castHom hsM (ZMod s)) h1
      rwa [map_natCast, map_neg, map_one] at this
    have h0 : ((p + 2 : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    rw [h1s] at h0
    have : (1 : ZMod s) = 0 := by linear_combination h0
    exact one_ne_zero this

end A8A185956

theorem OMA.solution : OMA.R_oeis_a185956_R1.H1 := A8A185956.h1
