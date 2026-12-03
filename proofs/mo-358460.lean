import OMAStatements.S_mo_358460

theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  intro G _ _ n _ _ ρ w f
  unfold OMA.S_mo_358460.fourier OMA.S_mo_358460.laplacian
  have key : ∀ g : G, ∑ x, (w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ) =
      ∑ y, (w g • (ρ g : Matrix n n ℂ)) * (f y • (ρ y : Matrix n n ℂ)) := by
    intro g
    rw [← Fintype.sum_equiv (Equiv.mulLeft g) (fun y => (w g * f y) • (ρ (g * y) : Matrix n n ℂ))
      (fun x => (w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ))]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_mul_smul_comm, map_mul, Units.val_mul]
    · intro y
      simp
  have h1 : ∀ x : G, (∑ g, w g * (f x - f (g⁻¹ * x))) • (ρ x : Matrix n n ℂ) =
      (∑ g, w g) • (f x • (ρ x : Matrix n n ℂ)) - ∑ g, (w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ) := by
    intro x
    have h : ∑ g, w g * (f x - f (g⁻¹ * x)) = (∑ g, w g) * f x - ∑ g, w g * f (g⁻¹ * x) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [h, sub_smul, ← smul_smul, Finset.sum_smul (f := fun g => w g * f (g⁻¹ * x))]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sub_mul, smul_mul_assoc, one_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun x g => (w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ))]
  simp_rw [key]
