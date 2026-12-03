import OMAStatements.S_mo_457964


namespace ZA457964
open OMA.S_mo_457964 MonoidAlgebra

lemma fc {k G : Type} [Field k] [Group G] (f e : MonoidAlgebra k G) :
    fourierCoordinate f e = f * e := by
  unfold fourierCoordinate
  rw [← Finsupp.sum_mul, MonoidAlgebra.sum_coeff_single]

end ZA457964

open ZA457964 OMA.S_mo_457964 MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  intro k G ι _ _ _ _ p _ _ _ e hcomm hidem hprim horth hsum
  have hmem : ∀ (f : MonoidAlgebra k G) (i : ι), (f * e i) * e i = f * e i := by
    intro f i
    rw [mul_assoc, hidem i]
  let F : MonoidAlgebra k G ≃ (∀ i, block (e i)) :=
    { toFun := fun f i => (Subtype.mk (f * e i) (hmem f i) : block (e i))
      invFun := fun v => ∑ i, (v i).val
      left_inv := by
        intro f
        show ∑ i, f * e i = f
        rw [← Finset.mul_sum, hsum, mul_one]
      right_inv := by
        intro v
        funext i
        apply Subtype.ext
        show (∑ j, (v j).val) * e i = (v i).val
        rw [Finset.sum_mul, Finset.sum_eq_single i]
        · exact (v i).property
        · intro j _ hji
          have hj : (v j).val * e j = (v j).val := (v j).property
          calc (v j).val * e i = ((v j).val * e j) * e i := by rw [hj]
            _ = (v j).val * (e j * e i) := by rw [mul_assoc]
            _ = 0 := by rw [horth j i hji, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h }
  refine ⟨F, ?_, ?_, ?_⟩
  · intro f i
    exact (fc f (e i)).symm
  · intro v
    rfl
  · intro f g i
    show (f * g) * e i = (f * e i) * (g * e i)
    calc (f * g) * e i = (f * g) * (e i * e i) := by rw [hidem i]
      _ = f * (g * e i) * e i := by simp only [mul_assoc]
      _ = f * (e i * g) * e i := by rw [hcomm i g]
      _ = (f * e i) * (g * e i) := by simp only [mul_assoc]
