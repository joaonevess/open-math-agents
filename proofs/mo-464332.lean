import OMAStatements.S_mo_464332

namespace Aux464332

theorem key (G : Type) [Group G] [Fintype G] (hnt : Nontrivial G)
    (htrans : ∀ g h : G, g ≠ 1 → h ≠ 1 → ∃ φ : G ≃* G, φ g = h) :
      ∃ p : ℕ, p.Prime ∧ (∀ g : G, g ^ p = 1) ∧ ∀ a b : G, a * b = b * a := by
  have hcard : 1 < Fintype.card G := Fintype.one_lt_card
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := Fintype.card G) (by omega)
  have := Fact.mk hp
  obtain ⟨g0, hg0⟩ := exists_prime_orderOf_dvd_card p hpd
  have hg0ne : g0 ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hg0
    exact hp.one_lt.ne' hg0.symm
  have hpow : ∀ g : G, g ^ p = 1 := by
    intro g
    by_cases hg : g = 1
    · simp [hg]
    · obtain ⟨φ, hφ⟩ := htrans g0 g hg0ne hg
      have : orderOf g = p := by rw [← hφ, MulEquiv.orderOf_eq, hg0]
      rw [← this]; exact pow_orderOf_eq_one g
  have hP : IsPGroup p G := fun g => ⟨1, by simpa using hpow g⟩
  have hcn : Nontrivial (Subgroup.center G) := hP.center_nontrivial
  obtain ⟨z, hz, hz1⟩ := (Subgroup.nontrivial_iff_exists_ne_one _).mp hcn
  have hzc := Subgroup.mem_center_iff.mp hz
  have hcentral : ∀ h x : G, x * h = h * x := by
    intro h x
    by_cases hh : h = 1
    · simp [hh]
    · obtain ⟨φ, hφ⟩ := htrans z h (by simpa using hz1) hh
      have h1 : x = φ (φ.symm x) := by simp
      rw [← hφ]
      calc x * φ z = φ (φ.symm x) * φ z := by rw [← h1]
        _ = φ (φ.symm x * z) := (map_mul φ _ _).symm
        _ = φ (z * φ.symm x) := by rw [hzc (φ.symm x)]
        _ = φ z * φ (φ.symm x) := map_mul φ _ _
        _ = φ z * x := by rw [← h1]
  exact ⟨p, hp, hpow, fun a b => hcentral b a⟩

end Aux464332

theorem OMA.solution : type_of% @OMA.S_mo_464332.main := by
  intro G _ _ hnt htrans
  exact Aux464332.key G hnt htrans
