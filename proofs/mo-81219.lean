import OMAStatements.S_mo_81219

namespace ZetaAux

open MvPolynomial

lemma sum_pow_prime {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (h0 : (p : R) = 0)
    {ι : Type*} (s : Finset ι) (g : ι → R) : (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, g i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (g a) (∑ i ∈ s, g i)
    rw [hr, h0]; simp

lemma natCast_unit {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) (h0 : (p : A) = 0) {n : ℕ}
    (hn : ¬ p ∣ n) : ∃ a : A, (n : A) * a = 1 := by
  have hc : Nat.Coprime n p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp.one_lt
  refine ⟨(m : A), ?_⟩
  rw [← Nat.cast_mul]
  have : n * m = p * (n * m / p) + 1 := by have := Nat.div_add_mod (n * m) p; omega
  rw [this]; push_cast; rw [h0]; simp

lemma dvd_of_pderiv_zero {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) (h0 : (p : A) = 0)
    {σ : Type*} (f : MvPolynomial σ A) (hf : ∀ i, pderiv i f = 0) (d : σ →₀ ℕ)
    (hd : d ∈ f.support) (i : σ) : p ∣ d i := by
  classical
  by_contra hn
  have hdi : d i ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  obtain ⟨a, ha⟩ := natCast_unit hp h0 hn
  have hc := coeff_pderiv (R := A) (i := i) f (d - Finsupp.single i 1)
  rw [hf i] at hc
  have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hdi)
  have hd' : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
  have hdi' : ((d - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) + 1 = d i := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  rw [hd'] at hc
  have hc2 : coeff d f * ((d i : ℕ) : A) = 0 := by
    have : (((d - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : A) + 1 = ((d i : ℕ) : A) := by
      rw [← hdi']; push_cast; ring
    rw [this] at hc
    simpa using hc.symm
  have : coeff d f = 0 := by
    calc coeff d f = coeff d f * (((d i : ℕ) : A) * a) := by rw [ha, mul_one]
      _ = (coeff d f * ((d i : ℕ) : A)) * a := by ring
      _ = 0 := by rw [hc2, zero_mul]
  exact (MvPolynomial.mem_support_iff.mp hd) this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_81219.main := by
  intro p hp A _ h0 hperf σ f hD
  classical
  have hf : ∀ i, MvPolynomial.pderiv i f = 0 := fun i => by
    have := KaehlerDifferential.mvPolynomialBasis_repr_apply A σ f i
    rw [hD] at this
    simpa using this.symm
  choose b hb using hperf
  have hdvd := ZetaAux.dvd_of_pderiv_zero hp h0 f hf
  let e : (σ →₀ ℕ) → (σ →₀ ℕ) := fun d => d.mapRange (· / p) (Nat.zero_div p)
  have he : ∀ d ∈ f.support, p • e d = d := by
    intro d hd
    ext i
    simp only [e, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (hdvd d hd i)
  have h0' : ((p : ℕ) : MvPolynomial σ A) = 0 := by
    rw [← map_natCast (MvPolynomial.C : A →+* MvPolynomial σ A), h0, map_zero]
  refine ⟨∑ d ∈ f.support, MvPolynomial.monomial (e d) (b (MvPolynomial.coeff d f)), ?_⟩
  rw [ZetaAux.sum_pow_prime hp h0']
  conv_lhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.monomial_pow, he d hd, hb]
