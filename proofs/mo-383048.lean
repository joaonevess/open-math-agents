import OMAStatements.S_mo_383048

namespace ZetaAux

theorem sqrt17 : ∃ r : ℤ_[2], r ^ 2 = 17 := by
  have hF : ‖(Polynomial.X ^ 2 - Polynomial.C (17 : ℤ_[2]) : Polynomial ℤ_[2]).aeval (1 : ℤ_[2])‖ <
      ‖(Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C (17 : ℤ_[2]) : Polynomial ℤ_[2])).aeval
        (1 : ℤ_[2])‖ ^ 2 := by
    have h1 : (Polynomial.X ^ 2 - Polynomial.C (17 : ℤ_[2]) : Polynomial ℤ_[2]).aeval (1 : ℤ_[2]) =
        ((-16 : ℤ) : ℤ_[2]) := by
      simp; norm_num
    have h2 : (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C (17 : ℤ_[2]) :
        Polynomial ℤ_[2])).aeval (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by
      simp; norm_num
    rw [h1, h2, PadicInt.norm_p]
    have h3 : ‖(((-16 : ℤ)) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(4 : ℕ) : ℤ) := by
      rw [PadicInt.norm_int_le_pow_iff_dvd]
      norm_num
    have h4 : ((2 : ℕ) : ℝ) ^ (-(4 : ℕ) : ℤ) < (((2 : ℕ) : ℝ)⁻¹) ^ 2 := by
      norm_num
    exact lt_of_le_of_lt h3 h4
  obtain ⟨z, hz, -⟩ := hensels_lemma hF
  refine ⟨z, ?_⟩
  simp at hz
  linear_combination hz

theorem no_sqrt17 (q : ℕ) [Fact q.Prime] (hq : (q : ZMod 17) = 3) :
    ¬ ∃ z : ℤ_[q], z ^ 2 = 17 := by
  rintro ⟨z, hz⟩
  have h1 : (PadicInt.toZMod z) ^ 2 = (17 : ZMod q) := by
    have := congrArg (PadicInt.toZMod (p := q)) hz
    rw [map_pow, map_ofNat] at this
    exact this
  have h2 : IsSquare (17 : ZMod q) := ⟨PadicInt.toZMod z, by rw [← h1]; ring⟩
  have h6 : ¬ IsSquare (3 : ZMod 17) := by decide
  have hq2 : q ≠ 2 := by
    rintro rfl
    revert hq
    decide
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h3 := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := q) (by norm_num) hq2
  have h4 : IsSquare ((17 : ℕ) : ZMod q) := by simpa using h2
  have h5 := h3.2 h4
  rw [hq] at h5
  exact h6 h5

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_383048.main := by
  rintro ⟨S, _, _, hGC⟩
  obtain ⟨e2⟩ := hGC 2
  obtain ⟨r, hr⟩ := ZetaAux.sqrt17
  have hx : (e2.symm r) ^ 2 = 17 := by
    rw [← map_pow, hr]
    exact map_ofNat e2.symm 17
  obtain ⟨⟨s, d⟩, hsd⟩ := IsLocalization.surj
    (M := (OMA.S_mo_383048.denominators 2).map (Int.castRingHom S)) (e2.symm r)
  obtain ⟨n, hnD, hn⟩ := Submonoid.mem_map.1 d.2
  have hsd' : e2.symm r * algebraMap S _ d.1 = algebraMap S _ s := hsd
  have hzero : algebraMap S (Localization ((OMA.S_mo_383048.denominators 2).map
      (Int.castRingHom S))) (17 * d.1 ^ 2 - s ^ 2) = 0 := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [← hsd', mul_pow, hx]
    ring
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff
    ((OMA.S_mo_383048.denominators 2).map (Int.castRingHom S)) _ _).1 hzero
  obtain ⟨m, hmD, hm⟩ := Submonoid.mem_map.1 t.2
  have hmD' : IsUnit ((m : ℤ) : ZMod 2) := by
    have := (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 hmD)
    simpa using this
  have hnD' : IsUnit ((n : ℤ) : ZMod 2) := by
    have := (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 hnD)
    simpa using this
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hmD'
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hnD'
  have hu : IsUnit (3 : ZMod 17) := ⟨⟨3, 6, by decide, by decide⟩, rfl⟩
  obtain ⟨q, hqgt, hqp, hq3⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (m.natAbs * n.natAbs)
  have hfact : Fact q.Prime := ⟨hqp⟩
  have hndvd : ∀ a : ℤ, a ≠ 0 → a.natAbs ∣ m.natAbs * n.natAbs → ¬ ((q : ℤ) ∣ a) := by
    intro a ha hdiv hq
    have h1 : q ∣ a.natAbs := Int.natCast_dvd.1 hq
    have h2 : q ≤ a.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 ha) h1
    have h3 : a.natAbs ≤ m.natAbs * n.natAbs :=
      Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.2 hm0) (Int.natAbs_pos.2 hn0)) hdiv
    omega
  have hmq : m ∈ OMA.S_mo_383048.denominators q := by
    refine Submonoid.mem_comap.2 ((IsUnit.mem_submonoid_iff _).2 ?_)
    have h0 : ((m : ℤ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hndvd m hm0 (Dvd.intro _ rfl)
    simpa using IsUnit.mk0 _ h0
  have hnq : n ∈ OMA.S_mo_383048.denominators q := by
    refine Submonoid.mem_comap.2 ((IsUnit.mem_submonoid_iff _).2 ?_)
    have h0 : ((n : ℤ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hndvd n hn0 (Dvd.intro_left _ rfl)
    simpa using IsUnit.mk0 _ h0
  obtain ⟨eq⟩ := hGC q
  have hT : IsUnit (algebraMap S (Localization ((OMA.S_mo_383048.denominators q).map
      (Int.castRingHom S))) (Int.castRingHom S m)) :=
    IsLocalization.map_units (M := (OMA.S_mo_383048.denominators q).map (Int.castRingHom S))
      (Localization ((OMA.S_mo_383048.denominators q).map (Int.castRingHom S)))
      ⟨Int.castRingHom S m, Submonoid.mem_map_of_mem _ hmq⟩
  have hD : IsUnit (algebraMap S (Localization ((OMA.S_mo_383048.denominators q).map
      (Int.castRingHom S))) (Int.castRingHom S n)) :=
    IsLocalization.map_units (M := (OMA.S_mo_383048.denominators q).map (Int.castRingHom S))
      (Localization ((OMA.S_mo_383048.denominators q).map (Int.castRingHom S)))
      ⟨Int.castRingHom S n, Submonoid.mem_map_of_mem _ hnq⟩
  have hrel := congrArg (algebraMap S (Localization ((OMA.S_mo_383048.denominators q).map
      (Int.castRingHom S)))) ht
  rw [← hm, ← hn] at hrel
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_zero] at hrel
  have hrel2 := (hT.mul_right_eq_zero).1 hrel
  have h3 := congrArg eq (sub_eq_zero.1 hrel2)
  simp only [map_mul, map_pow, map_ofNat] at h3
  obtain ⟨u, hu⟩ := hD.map eq
  refine ZetaAux.no_sqrt17 q hq3 ⟨eq (algebraMap S _ s) * ↑u⁻¹, ?_⟩
  rw [mul_pow, ← h3, ← hu, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
