import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2
import Mathlib

/-!
Coefficient lemmas for `PowerSeries.invOfUnit`, `residueField_card_eq_prime` and the Euler-product
evaluation `LFunction_rat_val` are taken from the merged proof of
WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1 (credit: @yhay81, Stepanov estimate and
rational-prime Euler-product majorant; @alex036, adaptation; Apache License 2.0; adapted from
HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1, PR 31794). The degree-two recurrence of the
local power series and its transfer to `E.LFunction` are new here.
-/

namespace A5BSDRec

open Polynomial Finset BigOperators
open scoped Classical

private lemma coeff_invOfUnit_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  cases k with
  | zero => simp
  | succ m => simp

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) = (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith


open NumberField IsDedekindDomain in
private lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]


open NumberField IsDedekindDomain in
private lemma LFunction_rat_val (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative ∧
    ∀ p' : Nat.Primes, ∀ k : ℕ,
      E.LFunction ((p' : ℕ) ^ k) =
        PowerSeries.coeff k ((E.baseChange
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletion ℚ)).localPowerSeries
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ)) := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) = loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_prime v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hloc_mult : ∀ v, (loc v).IsMultiplicative := fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow (q v)
      (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow (g v) (hg_const v)
  have hL_mult : E.LFunction.IsMultiplicative := by
    rw [hL_eq]
    exact ArithmeticFunction.isMultiplicative_eulerProduct loc hloc_mult
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  have hval : ∀ p' : Nat.Primes, ∀ k : ℕ,
      E.LFunction ((p' : ℕ) ^ k) =
        PowerSeries.coeff k (g ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p')) := by
    intro p' k
    set p : ℕ := p'.1
    have hp : p.Prime := p'.2
    let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
    have hqv₀ : q v₀ = p := by
      dsimp [q, v₀]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
    have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
    let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
    have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
      rw [hL_eq]
      exact hs₀ s (Finset.subset_insert v₀ s₀)
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
      rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
    have hother : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
        ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        intro m _
        simp [ArithmeticFunction.one_apply]
      | insert v t' hvt' ih =>
        intro m hm
        have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
        have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj (h.trans hqv₀.symm))
        have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
        have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
        have hterm : ∀ d ∈ m.divisorsAntidiagonal,
            loc v d.1 * (∏ w ∈ t', loc w) d.2 =
              if d = (1, 1) ∧ m = 1 then 1 else 0 := by
          intro d hd
          obtain ⟨hd_mul, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hd
          have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
          rw [ih hv₀_not' d.2 hd2_dvd]
          by_cases hd2 : d.2 = 1
          · rw [if_pos hd2, mul_one]
            have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd_mul
            by_cases hm1 : m = 1
            · subst hm1
              have hd1 : d.1 = 1 := hd1_eq
              have hd_pair : d = (1, 1) := Prod.ext hd1 hd2
              rw [if_pos ⟨hd_pair, rfl⟩, hd1, ArithmeticFunction.ofPowerSeries_apply_one, hg_const]
            · rw [if_neg (fun h => hm1 h.2)]
              rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
              · rfl
              · rintro ⟨j, hj⟩
                have hj0 : j ≠ 0 := by
                  intro hj0; subst hj0; rw [pow_zero] at hj; exact hm1 (hd1_eq.symm.trans hj.symm)
                have hqv_dvd_m : q v ∣ m := by
                  rw [← hd1_eq, ← hj]
                  exact dvd_pow_self (q v) hj0
                have hqv_dvd_pk : q v ∣ p ^ k := hqv_dvd_m.trans hm
                have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow hqv_dvd_pk
                exact hqv_ne ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqv_dvd_p)
          · rw [if_neg hd2, mul_zero, if_neg]
            rintro ⟨rfl, _⟩; exact hd2 rfl
        rw [Finset.sum_congr rfl hterm]
        by_cases hm1 : m = 1
        · subst hm1
          rw [if_pos rfl, Finset.sum_eq_single (1, 1)]
          · simp
          · intro d _ hd1; simp [hd1]
          · intro h; exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one 1, one_ne_zero⟩)).elim
        · rw [if_neg hm1]
          exact Finset.sum_eq_zero fun d _ => by simp [hm1]
    rw [hsplit, ArithmeticFunction.mul_apply]
    rw [Finset.sum_eq_single (p ^ k, 1)]
    · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
      dsimp [loc]
      rw [hqv₀, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
    · intro d hd hd_ne
      obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
      have hd2_dvd : d.2 ∣ p ^ k := Dvd.intro_left d.1 hd_mul
      rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 hd2_dvd]
      by_cases hd2 : d.2 = 1
      · exfalso
        rw [hd2, mul_one] at hd_mul
        exact hd_ne (Prod.ext hd_mul hd2)
      · rw [if_neg hd2, mul_zero]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim
  exact ⟨hL_mult, hval⟩

private lemma coeff_invOfUnit_one_eq (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) = if k = 0 then 1 else 0 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul, PowerSeries.coeff_one]

/-- Degree-two recurrence of the coefficients of a local power series: the constant is the
residue field cardinality at good reduction and `0` otherwise. -/
private lemma localPowerSeries_rec (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (k : ℕ) :
    PowerSeries.coeff (k + 2) (W.localPowerSeries R) =
      PowerSeries.coeff 1 (W.localPowerSeries R) * PowerSeries.coeff (k + 1) (W.localPowerSeries R) -
      (if (W.minimal R).HasGoodReduction R then (Nat.card (IsLocalRing.ResidueField R) : ℤ)
        else 0) * PowerSeries.coeff k (W.localPowerSeries R) := by
  by_cases hg : (W.minimal R).HasGoodReduction R
  · rw [if_pos hg]
    obtain ⟨a, hP⟩ : ∃ a : ℤ, W.localPolynomial R =
        1 - C a * X + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 :=
      ⟨_, by unfold WeierstrassCurve.localPolynomial; exact if_pos hg⟩
    obtain ⟨_, h1, hrec⟩ := coeff_invOfUnit_quad_rec a (Nat.card (IsLocalRing.ResidueField R) : ℤ)
    have hg' : W.localPowerSeries R = PowerSeries.invOfUnit
        (((1 - C a * X + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 : ℤ[X])) :
          PowerSeries ℤ) 1 := by
      rw [WeierstrassCurve.localPowerSeries, hP]
    rw [hg', h1, hrec k]
  · rw [if_neg hg, zero_mul, sub_zero]
    by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
    · have hP : W.localPolynomial R = 1 - X := by
        unfold WeierstrassCurve.localPolynomial; simp only [if_neg hg, if_pos hs]
      have hg' : W.localPowerSeries R = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
        rw [WeierstrassCurve.localPowerSeries, hP]
        simp
      rw [hg', coeff_invOfUnit_one_sub_X, coeff_invOfUnit_one_sub_X, coeff_invOfUnit_one_sub_X,
        mul_one]
    · by_cases hm : (W.minimal R).HasMultiplicativeReduction R
      · have hP : W.localPolynomial R = 1 + X := by
          unfold WeierstrassCurve.localPolynomial; simp only [if_neg hg, if_neg hs, if_pos hm]
        have hg' : W.localPowerSeries R = PowerSeries.invOfUnit (1 + PowerSeries.X) 1 := by
          rw [WeierstrassCurve.localPowerSeries, hP]
          simp
        rw [hg', coeff_invOfUnit_one_add_X, coeff_invOfUnit_one_add_X, coeff_invOfUnit_one_add_X]
        ring
      · have hP : W.localPolynomial R = 1 := by
          unfold WeierstrassCurve.localPolynomial; simp only [if_neg hg, if_neg hs, if_neg hm]
        have hg' : W.localPowerSeries R = PowerSeries.invOfUnit 1 1 := by
          rw [WeierstrassCurve.localPowerSeries, hP]
          simp
        rw [hg', coeff_invOfUnit_one_eq, coeff_invOfUnit_one_eq, coeff_invOfUnit_one_eq]
        simp

open NumberField IsDedekindDomain in
private lemma residueField_card_symm (p' : Nat.Primes) :
    Nat.card (IsLocalRing.ResidueField
      (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ)) =
      (p' : ℕ) := by
  rw [residueField_card_eq_prime, Equiv.apply_symm_apply]

open NumberField IsDedekindDomain in
theorem LFunction_rec (E : WeierstrassCurve ℚ) (p' : Nat.Primes) (k : ℕ) :
    E.LFunction ((p' : ℕ) ^ (k + 2)) =
      E.LFunction (p' : ℕ) * E.LFunction ((p' : ℕ) ^ (k + 1)) -
      (if ((E.baseChange
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletion ℚ)).minimal
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ)).HasGoodReduction
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ)
        then ((p' : ℕ) : ℤ) else 0) * E.LFunction ((p' : ℕ) ^ k) := by
  obtain ⟨-, hval⟩ := LFunction_rat_val E
  have h1 : E.LFunction (p' : ℕ) = E.LFunction ((p' : ℕ) ^ 1) := by rw [pow_one]
  rw [h1, hval, hval, hval, hval]
  have := localPowerSeries_rec
    (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ)
    (E.baseChange (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletion ℚ)) k
  rw [residueField_card_symm] at this
  exact this

end A5BSDRec

open NumberField IsDedekindDomain in
open scoped Classical in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2.H1 := by
  intro A B _ _ E p hp c k
  have key := A5BSDRec.LFunction_rec E ⟨p, hp⟩ k
  have hc : c = if ((E.baseChange
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).adicCompletion ℚ)).minimal
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).adicCompletionIntegers ℚ)).HasGoodReduction
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).adicCompletionIntegers ℚ)
        then (p : ℤ) else 0 := by
    show (if _ then _ else _) = _
    by_cases hg : ((E.baseChange
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).adicCompletion ℚ)).minimal
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).adicCompletionIntegers ℚ)).HasGoodReduction
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).adicCompletionIntegers ℚ)
    · rw [if_pos hg, if_pos ⟨_, A5BSDRec.residueField_card_symm ⟨p, hp⟩, hg⟩]
    · rw [if_neg hg, if_neg]
      rintro ⟨v, hv, hgv⟩
      have hv' : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v = ⟨p, hp⟩ := by
        apply Subtype.ext
        rw [← A5BSDRec.residueField_card_eq_prime v]
        exact hv
      have hv'' : v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩ := by
        rw [← hv', Equiv.symm_apply_apply]
      subst hv''
      exact hg hgv
  rw [hc]
  exact key

