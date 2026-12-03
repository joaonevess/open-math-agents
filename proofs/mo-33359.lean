import OMAStatements.S_mo_33359

theorem OMA.solution : type_of% @OMA.S_mo_33359.main := by
  intro n K h
  have h2 : (∑ j ∈ Finset.range n, (1 - K) ^ j) * (1 - (1 - K)) = 1 - (1 - K) ^ n :=
    geom_sum_mul_neg (1 - K) n
  unfold OMA.S_mo_33359.alternatingInverse
  rw [sub_sub_cancel] at h2
  rw [h2, h]
  simp
