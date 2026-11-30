import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R2
import Mathlib

open Filter


namespace A5AND

open Filter ArithmeticFunction

lemma bern (q i : ℕ) : q ^ (i + 2) + 2 * q ^ (i + 1) ≤ (q + 1) ^ (i + 2) := by
  have h1 : q ^ i ≤ (q + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ q) i
  have e1 : (q + 1) ^ (i + 2) = (q + 1) ^ i * (q + 1) ^ 2 := pow_add _ _ _
  have e3 : q ^ i * (q + 1) ^ 2 = q ^ (i + 2) + 2 * q ^ (i + 1) + q ^ i := by ring
  calc q ^ (i + 2) + 2 * q ^ (i + 1) ≤ q ^ i * (q + 1) ^ 2 := by omega
    _ ≤ (q + 1) ^ i * (q + 1) ^ 2 := Nat.mul_le_mul_right _ h1
    _ = (q + 1) ^ (i + 2) := e1.symm

lemma gap (q j s p : ℕ) (hj : 2 ≤ j) (hs : s * s ≤ p) (hp : p < q ^ j) :
    q ^ j + 2 * s < (q + 1) ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have hq : s < q ^ (i + 1) := by
    by_contra h
    push Not at h
    have h2 : q ^ (i + 2) ≤ q ^ (i + 1) * q ^ (i + 1) := by
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · simp
      · rw [← pow_add]
        exact Nat.pow_le_pow_right hq0 (by omega)
    have h3 : q ^ (i + 1) * q ^ (i + 1) ≤ s * s := Nat.mul_le_mul h h
    omega
  have := bern q i
  omega

lemma card_bound (p : ℕ) :
    ((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k)).card ≤
      Nat.log 2 (3 * p) := by
  have hs : p.sqrt * p.sqrt ≤ p := Nat.sqrt_le p
  have hsp : p.sqrt ≤ p := Nat.sqrt_le_self p
  have hmaps : ∀ k ∈ (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k),
      k.factorization k.minFac ∈ Finset.Icc 2 (Nat.log 2 (3 * p)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
    obtain ⟨⟨hk1, hk2⟩, hnp, hpp⟩ := hk
    have hk_eq := hpp.minFac_pow_factorization_eq
    have hmp : k.minFac.Prime := Nat.minFac_prime hpp.ne_one
    have hj1 : k.factorization k.minFac ≠ 1 := by
      intro h
      apply hnp
      rw [← hk_eq, h, pow_one]
      exact hmp
    have hj0 : k.factorization k.minFac ≠ 0 := by
      intro h
      rw [h, pow_zero] at hk_eq
      exact hpp.ne_one hk_eq.symm
    rw [Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ k.factorization k.minFac ≤ k.minFac ^ k.factorization k.minFac :=
          Nat.pow_le_pow_left hmp.two_le _
      _ = k := hk_eq
      _ ≤ 3 * p := by omega
  have key : ∀ a ∈ (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k),
      ∀ b ∈ (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k),
      a.factorization a.minFac = b.factorization b.minFac → a.minFac < b.minFac → False := by
    intro a ha b hb hf hlt
    have hj2 := (Finset.mem_Icc.mp (hmaps a ha)).1
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
    have ea := ha.2.2.minFac_pow_factorization_eq
    have eb := hb.2.2.minFac_pow_factorization_eq
    rw [← hf] at eb
    have g := gap a.minFac (a.factorization a.minFac) p.sqrt p hj2 hs (by rw [ea]; omega)
    have hb' : (a.minFac + 1) ^ (a.factorization a.minFac) ≤
        b.minFac ^ (a.factorization a.minFac) := Nat.pow_le_pow_left hlt _
    omega
  have hinj : Set.InjOn (fun k => k.factorization k.minFac)
      ((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k) : Set ℕ) := by
    intro a ha b hb hf
    simp only [Finset.mem_coe] at ha hb
    simp only at hf
    rcases lt_trichotomy a.minFac b.minFac with h | h | h
    · exact (key a ha b hb hf h).elim
    · have ea := (Finset.mem_filter.mp ha).2.2.minFac_pow_factorization_eq
      have eb := (Finset.mem_filter.mp hb).2.2.minFac_pow_factorization_eq
      rw [← ea, ← eb, hf, h]
    · exact (key b hb a ha hf.symm h).elim
  calc ((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k)).card
      ≤ (Finset.Icc 2 (Nat.log 2 (3 * p))).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ Nat.log 2 (3 * p) := by simp

lemma sum_bound (p : ℕ) (hp : 1 ≤ p) :
    (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt) with ¬ k.Prime, vonMangoldt k) ≤
      (Nat.log 2 (3 * p) : ℝ) * Real.log (3 * (p : ℝ)) := by
  have hsp : p.sqrt ≤ p := Nat.sqrt_le_self p
  have e : (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt) with ¬ k.Prime, vonMangoldt k) =
      ∑ k ∈ (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k),
        vonMangoldt k := by
    rw [← Finset.filter_filter]
    exact (Finset.sum_filter_of_ne (fun x _ hx => vonMangoldt_ne_zero_iff.mp hx)).symm
  rw [e]
  calc ∑ k ∈ (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k),
        vonMangoldt k
      ≤ ∑ k ∈ (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k),
        Real.log (3 * (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
        have hk3 : (k : ℝ) ≤ 3 * (p : ℝ) := by
          have : k ≤ 3 * p := by omega
          exact_mod_cast this
        have hk0 : (0 : ℝ) < k := by
          have : 0 < k := by omega
          exact_mod_cast this
        exact vonMangoldt_le_log.trans (Real.log_le_log hk0 hk3)
    _ = (((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k)).card : ℝ) *
        Real.log (3 * (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.log 2 (3 * p) : ℝ) * Real.log (3 * (p : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by
          have : (1 : ℝ) ≤ p := by exact_mod_cast hp
          linarith))
        exact_mod_cast card_bound p

lemma asym : ∃ P0 : ℕ, ∀ p ≥ P0,
    (Nat.log 2 (3 * p) : ℝ) * Real.log (3 * (p : ℝ)) ≤ Real.sqrt p / 2 := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have ht : Tendsto (fun p : ℕ => 3 * (p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  obtain ⟨P0, hP0⟩ := eventually_atTop.mp
    ((ht.eventually h).and (ht.eventually (eventually_ge_atTop 3)))
  refine ⟨P0, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hP0 p hp
  have hx : (0 : ℝ) < 3 * p := by linarith
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have hlog0 : 0 ≤ Real.log (3 * (p : ℝ)) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (by positivity)] at h1
  have hL : (Nat.log 2 (3 * p) : ℝ) * Real.log 2 ≤ Real.log (3 * (p : ℝ)) := by
    have h2pow : 2 ^ Nat.log 2 (3 * p) ≤ 3 * p := Nat.pow_log_le_self 2 (by omega)
    have hc : ((2 ^ Nat.log 2 (3 * p) : ℕ) : ℝ) ≤ ((3 * p : ℕ) : ℝ) := by exact_mod_cast h2pow
    have := Real.log_le_log (by positivity) hc
    push_cast at this
    rw [Real.log_pow] at this
    exact this
  have hsq : ((3 * (p : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (3 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]
    norm_num
  have hs3 : Real.sqrt (3 * (p : ℝ)) ≤ 2 * Real.sqrt p := by
    rw [Real.sqrt_mul (by norm_num)]
    have h34 : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlsq : Real.log (3 * (p : ℝ)) ^ 2 ≤ (1 / 16) * Real.sqrt (3 * p) := by
    have := pow_le_pow_left₀ hlog0 h1 2
    rw [mul_pow, hsq] at this
    linarith
  have hLn : (Nat.log 2 (3 * p) : ℝ) ≤ 2 * Real.log (3 * (p : ℝ)) := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 (3 * p) := Nat.cast_nonneg _
    nlinarith
  calc (Nat.log 2 (3 * p) : ℝ) * Real.log (3 * (p : ℝ))
      ≤ 2 * Real.log (3 * (p : ℝ)) * Real.log (3 * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hLn hlog0
    _ = 2 * Real.log (3 * (p : ℝ)) ^ 2 := by ring
    _ ≤ 2 * ((1 / 16) * Real.sqrt (3 * p)) := by linarith
    _ ≤ Real.sqrt p / 2 := by nlinarith [Real.sqrt_nonneg (p : ℝ)]

end A5AND

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2 := by
  obtain ⟨P0, hP0⟩ := A5AND.asym
  refine Filter.eventually_atTop.mpr ⟨P0 + 1, fun n hn => ?_⟩
  intro p
  have hpn : n ≤ p := (Nat.nth_strictMono Nat.infinite_setOf_prime).id_le n
  exact (A5AND.sum_bound p (by omega)).trans (hP0 p (by omega))
