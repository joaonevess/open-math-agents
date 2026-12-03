import OMAStatements.S_mo_273693

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273693.main) := by
  intro h
  let φ : MvPolynomial (Fin 1) (PowerSeries ℚ) →+* LaurentSeries ℚ :=
    MvPolynomial.eval₂Hom (HahnSeries.ofPowerSeries ℤ ℚ)
      (fun _ => HahnSeries.single (-1 : ℤ) (1 : ℚ))
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨N, hN, hirr⟩ := h ℚ 1 (RingHom.ker φ) hprime
  have h1 : (1 - MvPolynomial.C (PowerSeries.X : PowerSeries ℚ) * MvPolynomial.X 0) ∈
      RingHom.ker φ := by
    rw [RingHom.mem_ker]
    simp only [φ, map_sub, map_one, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp
  have hempty : {p : PrimeSpectrum (MvPolynomial (Fin 1) (PowerSeries ℚ)) |
      RingHom.ker φ ≤ p.asIdeal ∧
        (MvPolynomial.C (PowerSeries.X : PowerSeries ℚ)) ^ N ∈ p.asIdeal} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hI, hN'⟩
    have ht : MvPolynomial.C (PowerSeries.X : PowerSeries ℚ) ∈ p.asIdeal :=
      p.isPrime.mem_of_pow_mem N hN'
    have h2 : (1 : MvPolynomial (Fin 1) (PowerSeries ℚ)) ∈ p.asIdeal := by
      have := p.asIdeal.add_mem (hI h1)
        (p.asIdeal.mul_mem_right (MvPolynomial.X 0) ht)
      simpa using this
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  rw [hempty] at hirr
  exact Set.not_nonempty_empty hirr.nonempty
