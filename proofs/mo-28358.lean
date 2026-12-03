import OMAStatements.S_mo_28358

theorem OMA.solution : type_of% @OMA.S_mo_28358.main := by
  intro n hn V hV
  obtain ⟨h0, h1, -⟩ := hV
  have hJ : (Matrix.of (fun _ _ => (1 : ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) =
      Matrix.replicateCol Unit (fun _ : Fin n => (1 : ZMod 2)) *
        Matrix.replicateRow Unit (fun _ : Fin n => (1 : ZMod 2)) := by
    ext i j
    simp [Matrix.mul_apply]
  have hmap : V.map (Int.castRingHom (ZMod 2)) =
      1 + Matrix.replicateCol Unit (fun _ : Fin n => (1 : ZMod 2)) *
        Matrix.replicateRow Unit (fun _ : Fin n => (1 : ZMod 2)) := by
    rw [← hJ]
    ext i j
    by_cases hij : i = j
    · subst hij
      have : ((1 : ZMod 2) + 1) = 0 := by decide
      simp [h0, this]
    · rcases h1 i j hij with h | h
      · simp [h, Matrix.one_apply_ne hij]
      · have : ((-1 : ZMod 2)) = 1 := by decide
        simp [h, Matrix.one_apply_ne hij, this]
  have hdet : (Int.castRingHom (ZMod 2)) V.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one_add_replicateCol_mul_replicateRow]
    obtain ⟨m, hm⟩ := hn
    subst hm
    have : ((m + m : ℕ) : ZMod 2) = 0 := by
      push_cast
      have : ((m : ZMod 2) + m) = 0 := by
        rw [← two_mul]; have : (2 : ZMod 2) = 0 := by decide
        rw [this, zero_mul]
      exact this
    simp [dotProduct, this]
  rw [Int.odd_iff]
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp (by simpa using hdet : ((V.det : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2))
  omega
