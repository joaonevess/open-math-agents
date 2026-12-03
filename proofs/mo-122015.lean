import OMAStatements.S_mo_122015

open OMA.S_mo_122015

namespace ZetaAux

theorem eq_one_of_mul_eq_one {H : Type*} [Group H] {x y : H} {m n : ℕ}
    (hxy : x * y = 1) (hx : x ^ m = 1) (hy : y ^ n = 1) (hmn : Nat.gcd m n = 1) : x = 1 := by
  have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  have hxn : x ^ n = 1 := by
    have : (x⁻¹) ^ n = 1 := by rw [← hyx]; exact hy
    simpa using this
  have h1 : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one hx
  have h2 : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hxn
  have h3 : orderOf x ∣ Nat.gcd m n := Nat.dvd_gcd h1 h2
  rw [hmn] at h3
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_122015.main := by
  intro G C _ _ M N _ hN x g hg hgx
  by_contra hg1
  apply hN
  obtain ⟨t, i, k, hk0, hk, hgt⟩ := M.stabilizer x g hgx hg1
  let φ : G →* G ⧸ N := QuotientGroup.mk' N
  have hφg : φ g = 1 := (QuotientGroup.eq_one_iff g).2 hg
  have hprod : φ (M.inertia 0) * φ (M.inertia 1) * φ (M.inertia 2) = 1 := by
    rw [← map_mul, ← map_mul, M.inertia_product, map_one]
  have hOrd : ∀ j, (φ (M.inertia j)) ^ (branchOrder j) = 1 := by
    intro j
    rw [← map_pow, ← M.inertia_order j, pow_orderOf_eq_one, map_one]
  have hprime : ∀ j, (branchOrder j).Prime := by
    intro j
    fin_cases j <;> simp [branchOrder] <;> norm_num
  have hone : φ (M.inertia i) = 1 := by
    have h1 : (φ (M.inertia i)) ^ k = 1 := by
      have e : φ g = φ t * (φ (M.inertia i)) ^ k * (φ t)⁻¹ := by
        rw [hgt, map_mul, map_mul, map_pow, map_inv]
      rw [hφg] at e
      calc (φ (M.inertia i)) ^ k
          = (φ t)⁻¹ * (φ t * (φ (M.inertia i)) ^ k * (φ t)⁻¹) * φ t := by group
        _ = 1 := by rw [← e]; group
    have h2 := orderOf_dvd_of_pow_eq_one h1
    have h3 := orderOf_dvd_of_pow_eq_one (hOrd i)
    rcases (Nat.dvd_prime (hprime i)).mp h3 with h | h
    · exact orderOf_eq_one_iff.mp h
    · have := Nat.le_of_dvd hk0 h2
      omega
  have h0 : φ (M.inertia 0) ^ 2 = 1 := by simpa [branchOrder] using hOrd 0
  have h1 : φ (M.inertia 1) ^ 3 = 1 := by simpa [branchOrder] using hOrd 1
  have h2 : φ (M.inertia 2) ^ 7 = 1 := by simpa [branchOrder] using hOrd 2
  have hall : ∀ j, φ (M.inertia j) = 1 := by
    have key : ∀ i : Fin 3, φ (M.inertia i) = 1 → ∀ j, φ (M.inertia j) = 1 := by
      intro i hi
      fin_cases i
      · have hb0 : φ (M.inertia 0) = 1 := hi
        have hb12 : φ (M.inertia 1) * φ (M.inertia 2) = 1 := by simpa [hb0] using hprod
        have hb1 : φ (M.inertia 1) = 1 := ZetaAux.eq_one_of_mul_eq_one hb12 h1 h2 (by norm_num)
        have hb2 : φ (M.inertia 2) = 1 := by simpa [hb1] using hb12
        intro j
        fin_cases j <;> simpa using ‹_›
      · have hb1 : φ (M.inertia 1) = 1 := hi
        have hb02 : φ (M.inertia 0) * φ (M.inertia 2) = 1 := by simpa [hb1] using hprod
        have hb0 : φ (M.inertia 0) = 1 := ZetaAux.eq_one_of_mul_eq_one hb02 h0 h2 (by norm_num)
        have hb2 : φ (M.inertia 2) = 1 := by simpa [hb0] using hb02
        intro j
        fin_cases j <;> simpa using ‹_›
      · have hb2 : φ (M.inertia 2) = 1 := hi
        have hb01 : φ (M.inertia 0) * φ (M.inertia 1) = 1 := by simpa [hb2] using hprod
        have hb0 : φ (M.inertia 0) = 1 := ZetaAux.eq_one_of_mul_eq_one hb01 h0 h1 (by norm_num)
        have hb1 : φ (M.inertia 1) = 1 := by simpa [hb0] using hb01
        intro j
        fin_cases j <;> simpa using ‹_›
    exact key i hone
  rw [eq_top_iff, ← M.generates, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  exact (QuotientGroup.eq_one_iff _).mp (hall j)
