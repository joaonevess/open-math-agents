import OMAStatements.S_mo_357900

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π _ hker g hg x hx
  have hord : ∀ y : H, π y = g → orderOf y = 2 * orderOf (y ^ 2) := by
    intro y hy
    have hdvd : 2 ∣ orderOf y := by
      have := orderOf_map_dvd π y
      rwa [hy, hg] at this
    rw [orderOf_pow' y two_ne_zero, Nat.gcd_eq_right hdvd]
    exact (Nat.mul_div_cancel' hdvd).symm
  refine ⟨?_, hord x hx, ?_⟩
  · have hg2 : g ^ 2 = 1 := by
      have := pow_orderOf_eq_one g
      rwa [hg] at this
    rw [MonoidHom.mem_ker, map_pow, hx, hg2]
  · ext n
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hk : x⁻¹ * y ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hx, hy, inv_mul_cancel]
      refine ⟨⟨x⁻¹ * y, hk⟩, ?_⟩
      have hc : Commute x (x⁻¹ * y) := by
        have := Subgroup.mem_center_iff.mp (hker hk) x
        exact this
      have : y ^ 2 = x ^ 2 * (x⁻¹ * y) ^ 2 := by
        rw [← hc.mul_pow]; simp
      show 2 * orderOf (x ^ 2 * (x⁻¹ * y) ^ 2) = orderOf y
      rw [← this]; exact (hord y hy).symm
    · rintro ⟨k, hk⟩
      refine ⟨x * k, ?_, ?_⟩
      · rw [map_mul, hx, MonoidHom.mem_ker.mp k.2, mul_one]
      · have hc : Commute x (k : H) := Subgroup.mem_center_iff.mp (hker k.2) x
        have hy : π (x * k) = g := by rw [map_mul, hx, MonoidHom.mem_ker.mp k.2, mul_one]
        rw [hord _ hy, hc.mul_pow, hk]
