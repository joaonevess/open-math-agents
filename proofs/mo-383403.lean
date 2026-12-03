import OMAStatements.S_mo_383403

namespace ZetaAux

open OMA.S_mo_383403

lemma natpow_cpow (p e : ℕ) (s : ℂ) : (((p ^ e : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

lemma cc_one (C : ℕ → ℕ → Type*) : cycleCoefficient C 1 = 1 := by
  simp [cycleCoefficient]

lemma cc_zero (C : ℕ → ℕ → Type*) : cycleCoefficient C 0 = 0 := by
  simp [cycleCoefficient]

lemma cc_mul (C : ℕ → ℕ → Type*) (hC : ∀ p, Nat.card (C p 0) = 1) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : Nat.Coprime m n) :
    cycleCoefficient C (m * n) = cycleCoefficient C m * cycleCoefficient C n := by
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [cycleCoefficient, hm, hn, hmn0, if_false]
  rw [Nat.factorization_mul hm hn]
  apply Finsupp.prod_add_index_of_disjoint
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hmn.disjoint_primeFactors

lemma cc_prime_pow (C : ℕ → ℕ → Type*) (hC : ∀ p, Nat.card (C p 0) = 1) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    cycleCoefficient C (p ^ e) = Nat.card (C p e) := by
  have h0 : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  simp only [cycleCoefficient, h0, if_false]
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact hC p

end ZetaAux

open OMA.S_mo_383403 in
theorem OMA.solution : type_of% @OMA.S_mo_383403.main := by
  intro C _ empty s hs
  have hmulF : ∀ {m n : ℕ}, Nat.Coprime m n →
      (cycleCoefficient C (m * n) : ℂ) * ((m * n : ℕ) : ℂ) ^ (-s) =
        ((cycleCoefficient C m : ℂ) * (m : ℂ) ^ (-s)) * ((cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s)) := by
    intro m n hmn
    by_cases hm : m = 0
    · subst hm
      have : n = 1 := by simpa using hmn
      subst this
      simp [ZetaAux.cc_zero]
    by_cases hn : n = 0
    · subst hn
      have : m = 1 := by simpa using hmn
      subst this
      simp [ZetaAux.cc_zero]
    rw [ZetaAux.cc_mul C empty hm hn hmn, Nat.cast_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have key := EulerProduct.eulerProduct_tprod
    (f := fun n : ℕ => (cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s))
    (by simp [ZetaAux.cc_one]) (fun hmn => hmulF hmn) hs (by simp [ZetaAux.cc_zero])
  rw [← key]
  refine tprod_congr fun p => tsum_congr fun e => ?_
  rw [ZetaAux.cc_prime_pow C empty p.2 e, ZetaAux.natpow_cpow, ← Complex.cpow_nat_mul]
  congr 2
  ring
