import OMAStatements.S_mo_426463

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  refine ⟨?_, ?_⟩
  · intro R _ h
    have key : ∀ x y z : R, (x * y * z) + (x * y * z) = 0 := by
      intro x y z
      have e1 : x * y * z = -(z * (x * y)) := h _ _
      have e2 : z * (x * y) = (z * x) * y := (mul_assoc _ _ _).symm
      have e3 : z * x = -(x * z) := h _ _
      have e4 : x * z * y = x * (z * y) := mul_assoc _ _ _
      have e5 : z * y = -(y * z) := h _ _
      have e6 : x * (y * z) = x * y * z := (mul_assoc _ _ _).symm
      have e7 : x * (-(y * z)) = -(x * (y * z)) := mul_neg _ _
      have : x * y * z = -(x * y * z) := by
        calc x * y * z = -(z * (x * y)) := e1
          _ = -((z * x) * y) := by rw [e2]
          _ = -((-(x * z)) * y) := by rw [e3]
          _ = x * z * y := by rw [neg_mul, neg_neg]
          _ = x * (z * y) := e4
          _ = x * (-(y * z)) := by rw [e5]
          _ = -(x * (y * z)) := e7
          _ = -(x * y * z) := by rw [e6]
      calc x * y * z + x * y * z = x * y * z + -(x * y * z) := by rw [← this]
        _ = 0 := add_neg_cancel _
    refine ⟨key, ?_⟩
    intro htor x y z l
    have h0 : x * y * z = 0 := htor _ (key x y z)
    rw [h0]
    induction l with
    | nil => rfl
    | cons a l ih => simpa using ih
  · intro R _ h
    have h2 : (2 : R) = 0 := by
      have := h 1 1
      rw [mul_one] at this
      calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := by rw [← this]
        _ = 0 := add_neg_cancel _
    refine ⟨h2, ?_⟩
    intro x y
    have hxy : x * y + x * y = 0 := by
      calc x * y + x * y = 2 * (x * y) := by rw [two_mul]
        _ = 0 := by rw [h2, zero_mul]
    have := h x y
    calc x * y = -(y * x) := h x y
      _ = y * x := by
        have h3 : y * x + y * x = 0 := by
          calc y * x + y * x = 2 * (y * x) := by rw [two_mul]
            _ = 0 := by rw [h2, zero_mul]
        exact neg_eq_of_add_eq_zero_right h3
