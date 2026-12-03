import OMAStatements.S_mo_262877

open OMA.S_mo_262877 in
theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 hA ε T hT
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := by
    intro c x hx
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hx
  have hTS : ∀ a ∈ 𝒜, (T - (1 / 2 : ℂ) • (T + star T)) * a ∈ K := by
    intro a ha
    obtain ⟨_, _, h3⟩ := hT a ha
    have e : (T - (1 / 2 : ℂ) • (T + star T)) * a = (1 / 2 : ℂ) • ((T - star T) * a) := by
      simp only [smul_mul_assoc, sub_mul, add_mul, smul_add, smul_sub]
      module
    rw [e]
    exact hsm _ _ h3
  have hstarS : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
    rw [star_smul, star_add, star_star, add_comm]
    simp
  have main1 : ∀ S : R, S = (1 / 2 : ℂ) • (T + star T) → star S = S →
      (∀ a ∈ 𝒜, (T - S) * a ∈ K) → IsKasparov K 𝒜 ε S := by
    intro S hS hSs hTS' a ha
    obtain ⟨h1, h2, h3⟩ := hT a ha
    have h3' : a * (star T - T) ∈ K := by
      obtain ⟨_, _, h3s⟩ := hT (star a) (hA a ha)
      have := hK _ h3s
      rw [star_mul, star_star, star_sub, star_star] at this
      exact this
    have kS : (S - T) * a ∈ K := by
      have := K.neg_mem (hTS' a ha)
      rw [← neg_mul, neg_sub] at this
      exact this
    have kS' : a * (S - T) ∈ K := by
      have e : a * (S - T) = (1 / 2 : ℂ) • (a * (star T - T)) := by
        rw [hS]
        simp only [mul_smul_comm, mul_sub, mul_add, smul_add, smul_sub]
        module
      rw [e]; exact hsm _ _ h3'
    have k3 : (T - star T) * (T * a) ∈ K := by
      have e : (T - star T) * (T * a) = (T - star T) * (T * a - ε a • (a * T)) +
          ε a • ((T - star T) * a * T) := by
        simp only [mul_sub, mul_smul_comm, mul_assoc, sub_mul]
        module
      rw [e]
      exact K.add_mem (K.mul_mem_left _ _ h1) (hsm _ _ (K.mul_mem_right _ _ h3))
    refine ⟨?_, ?_, ?_⟩
    · have e : S * a - ε a • (a * S) = (T * a - ε a • (a * T)) - (T - S) * a
          - ε a • (a * (S - T)) := by
        simp only [mul_sub, sub_mul, smul_sub]
        module
      rw [e]
      exact K.sub_mem (K.sub_mem h1 (hTS' a ha)) (hsm _ _ kS')
    · have e : (S * S - 1) * a = S * ((S - T) * a) + (T * T - 1) * a
          - (1 / 2 : ℂ) • ((T - star T) * (T * a)) := by
        rw [hS]
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, sub_mul, mul_sub, smul_add,
          smul_sub, mul_assoc, one_mul, smul_smul]
        module
      rw [e]
      exact K.sub_mem (K.add_mem (K.mul_mem_left _ _ kS) h2) (hsm _ _ k3)
    · rw [hSs, sub_self, zero_mul]; exact K.zero_mem
  refine ⟨main1 _ rfl hstarS hTS, hTS, ?_⟩
  intro γ hγ hγs hγT
  have hU : γ * star T * γ = -star T := by
    have := congrArg star hγT
    rw [star_mul, star_mul, star_neg, hγs] at this
    rw [mul_assoc]; exact this
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  rw [hγT, hU]
  module

