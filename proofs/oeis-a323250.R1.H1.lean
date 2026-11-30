import OMAReductions.R_oeis_a323250_R1

namespace A7A323250

open ArithmeticFunction

lemma two_mul_lt_two_pow (u : ℕ) (hu : 3 ≤ u) : 2 * u < 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma sum_div_eq {p e : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, d = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  rw [← sigma_one_apply, sigma_one_apply_prime_pow hp]

lemma pow_lt_sum {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e < ∑ d ∈ (p ^ e).divisors, d := by
  rw [sum_div_eq hp, Finset.sum_range_succ]
  have : 1 ≤ ∑ k ∈ Finset.range e, p ^ k := by
    calc 1 = p ^ 0 := by simp
      _ ≤ ∑ k ∈ Finset.range e, p ^ k :=
        Finset.single_le_sum (f := fun k => p ^ k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
  omega

lemma pow_succ_modEq {p e : ℕ} (hp : p.Prime) :
    p ^ (e + 1) ≡ 1 [MOD ∑ d ∈ (p ^ e).divisors, d] := by
  rw [sum_div_eq hp]
  have h := geom_sum_mul_add (p - 1) (e + 1)
  rw [Nat.sub_add_cancel hp.one_le] at h
  rw [← h]
  exact Nat.ModEq.symm (by
    show 1 % _ = ((∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) + 1) % _
    rw [Nat.mul_add_mod])

lemma sum_dvd {p e r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) :
    ∑ d ∈ (p ^ e).divisors, d ∣ ∑ d ∈ (p ^ e * r).divisors, d := by
  have hc : Nat.Coprime (p ^ e) r := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hr)
  rw [← sigma_one_apply, ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc]
  exact dvd_mul_right _ _

lemma card_le {p e r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) (_hr0 : 0 < r) :
    (p ^ e * r).divisors.card ≤ (e + 1) * r := by
  have hc : Nat.Coprime (p ^ e) r := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hr)
  rw [← sigma_zero_apply, isMultiplicative_sigma.map_mul_of_coprime hc,
    sigma_zero_apply_prime_pow hp, sigma_zero_apply]
  exact Nat.mul_le_mul_left _ (Nat.card_divisors_le_self r)

end A7A323250

theorem OMA.solution : OMA.R_oeis_a323250_R1.H1 := by
  intro p e r hp he hr hpr hcong
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  set M := ∑ d ∈ (p ^ (f + 2)).divisors, d with hM
  set τ := (p ^ (f + 2) * r).divisors.card with hτ
  have hc : (p ^ (f + 2) * r) ^ 3 ≡ τ [MOD M] :=
    Nat.ModEq.of_dvd (A7A323250.sum_dvd hp hpr) hcong
  have hone : p ^ (f + 3) ≡ 1 [MOD M] := A7A323250.pow_succ_modEq hp
  have hMgt : p ^ (f + 2) < M := A7A323250.pow_lt_sum hp (by omega)
  have hτle : τ ≤ (f + 3) * r := A7A323250.card_le hp hpr (by omega)
  have p3 : p ^ f * r ^ 3 ≡ τ [MOD M] := by
    have h1 : (p ^ (f + 2) * r) ^ 3 ≡ p ^ f * r ^ 3 [MOD M] := by
      have e1 : (p ^ (f + 2) * r) ^ 3 = p ^ f * r ^ 3 * (p ^ (f + 3)) ^ 2 := by ring
      rw [e1]
      simpa using (Nat.ModEq.refl (p ^ f * r ^ 3)).mul (hone.pow 2)
    exact h1.symm.trans hc
  have hp2 := hp.two_le
  refine ⟨?_, ?_, p3⟩
  · by_contra hcon
    push_neg at hcon
    have hA : p ^ f * r ^ 3 < M := by
      calc p ^ f * r ^ 3 ≤ p ^ f * p ^ 2 := Nat.mul_le_mul_left _ hcon
        _ = p ^ (f + 2) := by ring
        _ < M := hMgt
    have hle : p ^ f * r ^ 3 ≤ τ := by
      have := Nat.mod_le τ M
      rw [← p3, Nat.mod_eq_of_lt hA] at this
      exact this
    have h2f : 2 ^ f ≤ p ^ f := Nat.pow_le_pow_left hp2 f
    have hf : f < 2 ^ f := Nat.lt_two_pow_self
    have hr2 : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr
    have : p ^ f * r ^ 3 ≤ (f + 3) * r := le_trans hle hτle
    have h4 : 2 ^ f * (2 * r) ≤ p ^ f * (r * r) := Nat.mul_le_mul h2f hr2
    have h5 : p ^ f * (r * r) * r ≤ (f + 3) * r := by
      calc p ^ f * (r * r) * r = p ^ f * r ^ 3 := by ring
        _ ≤ _ := this
    have h6 : p ^ f * (r * r) ≤ f + 3 := Nat.le_of_mul_le_mul_right h5 (by omega)
    nlinarith
  · intro t ht
    by_contra hcon
    push_neg at hcon
    obtain ⟨s, hs⟩ : ∃ s, f = 3 * t + 5 + s := ⟨f - (3 * t + 5), by omega⟩
    have hr3 : r ^ 3 < M := by
      calc r ^ 3 ≤ (2 ^ t) ^ 3 := Nat.pow_le_pow_left ht 3
        _ = 2 ^ (3 * t) := by ring
        _ ≤ 2 ^ (f + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ p ^ (f + 2) := Nat.pow_le_pow_left hp2 _
        _ < M := hMgt
    have hu := A7A323250.two_mul_lt_two_pow (2 * t + 4 + s) (by omega)
    have hpt : p ^ 3 * τ < M := by
      calc p ^ 3 * τ ≤ p ^ 3 * ((f + 3) * 2 ^ t) :=
            Nat.mul_le_mul_left _ (le_trans hτle (Nat.mul_le_mul_left _ ht))
        _ < p ^ 3 * (2 ^ t * 2 ^ (2 * t + 4 + s)) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            rw [mul_comm (f + 3)]
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            omega
        _ = p ^ 3 * 2 ^ (f - 1) := by
            rw [← pow_add]; congr 2; omega
        _ ≤ p ^ 3 * p ^ (f - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _)
        _ = p ^ (f + 2) := by rw [← pow_add]; congr 1; omega
        _ < M := hMgt
    have hc2 : r ^ 3 ≡ p ^ 3 * τ [MOD M] := by
      have e1 : p ^ 3 * (p ^ (f + 2) * r) ^ 3 = (p ^ (f + 3)) ^ 3 * r ^ 3 := by ring
      have h1 : p ^ 3 * (p ^ (f + 2) * r) ^ 3 ≡ r ^ 3 [MOD M] := by
        rw [e1]
        simpa using (hone.pow 3).mul (Nat.ModEq.refl (r ^ 3))
      exact h1.symm.trans ((Nat.ModEq.refl (p ^ 3)).mul hc)
    have heq : r ^ 3 = p ^ 3 * τ := by
      have := hc2
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hr3, Nat.mod_eq_of_lt hpt] at this
    have hdvd : p ∣ r ^ 3 := heq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) _
    exact hpr (hp.dvd_of_dvd_pow hdvd)
