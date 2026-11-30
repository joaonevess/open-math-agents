import OMAReductions.R_Green39_green_39_R1

open scoped Pointwise

theorem OMA.solution : OMA.R_Green39_green_39_R1.H1 := by
  intro h
  have : Nonempty {q : ℕ // q.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨P, hP⟩ := h (j + 1) (by omega)
  obtain ⟨q, hqP, hq⟩ := Nat.exists_infinite_primes P
  refine ⟨⟨q, hq⟩, ?_⟩
  rintro ⟨p, hp⟩ hpq
  have hqp : q ≤ p := hpq
  have hb := hP p hp (le_trans hqP hqp)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hk : Nat.sqrt p ≤ p := Nat.sqrt_le_self p
  simp only
  unfold Green39.proportionCoverable
  rw [dif_neg hp.ne_zero, if_neg (not_lt.mpr hk)]
  simp only
  set S := Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p)) with hSdef
  have hS : S.card = p.choose (Nat.sqrt p) := by
    rw [hSdef, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  have hsum := Finset.card_filter_add_card_filter_not (s := S)
    (fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)
  set c := (S.filter (fun A : Finset (ZMod p) =>
    ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)).card with hc
  set b := (S.filter (fun A : Finset (ZMod p) =>
    ¬ ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)).card with hbdef
  have hn : 0 < p.choose (Nat.sqrt p) := Nat.choose_pos hk
  rw [hS] at hsum
  have hnR : (0:ℝ) < (p.choose (Nat.sqrt p) : ℝ) := by exact_mod_cast hn
  have hsumR : (c:ℝ) + (b:ℝ) = (p.choose (Nat.sqrt p) : ℝ) := by exact_mod_cast hsum
  have hbR : ((j + 1 : ℕ) : ℝ) * (b:ℝ) ≤ (p.choose (Nat.sqrt p) : ℝ) := by exact_mod_cast hb
  push_cast at hbR
  have hj0 : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have hj' : 1 < ε * ((j:ℝ) + 1) := by rwa [div_lt_iff₀ hj0] at hj
  rw [hS]
  push_cast
  rw [Real.dist_eq]
  have e : (c:ℝ) / (p.choose (Nat.sqrt p) : ℝ) - 1 = -((b:ℝ) / (p.choose (Nat.sqrt p) : ℝ)) := by
    field_simp
    linarith
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_lt_iff₀ hnR]
  nlinarith
