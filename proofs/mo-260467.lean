import OMAStatements.S_mo_260467

open OMA.S_mo_260467

theorem OMA.solution : type_of% @OMA.S_mo_260467.main := by
  intro k _ n f _ m w c h
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial k))
    (Finset.univ : Finset (Fin m)) c
  have hb' : ∀ i, ∃ r : Polynomial k, algebraMap (Polynomial k) (ParameterField k) r =
      (b : Polynomial k) • c i := fun i => hb i (Finset.mem_univ i)
  choose a ha using hb'
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, a, ?_⟩
  have key : ∀ i, coeffMap k n (algebraMap (Polynomial k) (ParameterField k) (a i)) =
      coeffMap k n (algebraMap (Polynomial k) (ParameterField k) (b : Polynomial k)) *
        coeffMap k n (c i) := by
    intro i
    rw [ha i, Algebra.smul_def, map_mul]
  simp_rw [key, mul_assoc]
  rw [← Finset.mul_sum, h, mul_one]
