import OMAStatements.S_mo_218280

namespace ZetaAux

open OMA.S_mo_218280

theorem finite_level (n : ℕ) : {w : DyckWord | w.semilength = n}.Finite := by
  have : Finite DyckStep := Finite.of_surjective
    (fun b : Bool => if b then DyckStep.U else DyckStep.D)
    (by
      intro s
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩)
  have hf : {l : List DyckStep | l.length = 2 * n}.Finite := List.finite_length_eq DyckStep (2 * n)
  refine Set.Finite.of_finite_image (f := DyckWord.toList) (hf.subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    have := w.two_mul_semilength_eq_length
    simp only [Set.mem_ofPred_eq] at hw ⊢
    omega
  · intro x _ y _ h
    exact DyckWord.ext h

theorem bound_exists (ρ : LevelDistance) (n : ℕ) :
    ∃ B : ℕ, ∀ x y : DyckWord, x.semilength = n → y.semilength = n → ρ.dist x y ≤ B := by
  have hS := finite_level n
  obtain ⟨B, hB⟩ := ((hS.prod hS).image fun p : DyckWord × DyckWord => ρ.dist p.1 p.2).bddAbove
  exact ⟨B, fun x y hx hy => hB ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩

noncomputable def bnd (ρ : LevelDistance) (n : ℕ) : ℕ := Classical.choose (bound_exists ρ n)

theorem bnd_spec (ρ : LevelDistance) (x y : DyckWord) (h : x.semilength = y.semilength) :
    ρ.dist x y ≤ bnd ρ x.semilength :=
  Classical.choose_spec (bound_exists ρ x.semilength) x y rfl h.symm

noncomputable def pen (x : DyckWord) : ℝ := 1 / (1 + (depth x : ℝ))

theorem pen_pos (x : DyckWord) : 0 < pen x := by
  unfold pen; positivity

theorem pen_le_one (x : DyckWord) : pen x ≤ 1 := by
  unfold pen
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ depth x := Nat.cast_nonneg _
  linarith

theorem pen_lt (y z : DyckWord) (h : depth z < depth y) : pen y < pen z := by
  unfold pen
  apply one_div_lt_one_div_of_lt (by positivity)
  have : (depth z : ℝ) < depth y := by exact_mod_cast h
  linarith

noncomputable def K (ρ : LevelDistance) (x : DyckWord) : ℝ := (bnd ρ x.semilength : ℝ) + pen x

theorem K_pos (ρ : LevelDistance) (x : DyckWord) : 0 < K ρ x := by
  unfold K
  have := pen_pos x
  have : (0 : ℝ) ≤ bnd ρ x.semilength := Nat.cast_nonneg _
  linarith

open Classical in
noncomputable def dd (ρ : LevelDistance) (x y : DyckWord) : ℝ :=
  if x.semilength = y.semilength then (ρ.dist x y : ℝ) else K ρ x + K ρ y

theorem dd_same (ρ : LevelDistance) (x y : DyckWord) (h : x.semilength = y.semilength) :
    dd ρ x y = ρ.dist x y := by
  simp [dd, h]

theorem dd_diff (ρ : LevelDistance) (x y : DyckWord) (h : x.semilength ≠ y.semilength) :
    dd ρ x y = K ρ x + K ρ y := by
  simp [dd, h]

theorem dd_nonneg (ρ : LevelDistance) (x y : DyckWord) : 0 ≤ dd ρ x y := by
  by_cases h : x.semilength = y.semilength
  · rw [dd_same ρ x y h]; exact Nat.cast_nonneg _
  · rw [dd_diff ρ x y h]; exact add_nonneg (K_pos ρ x).le (K_pos ρ y).le

theorem dd_zero_iff (ρ : LevelDistance) (x y : DyckWord) : dd ρ x y = 0 ↔ x = y := by
  by_cases h : x.semilength = y.semilength
  · rw [dd_same ρ x y h]
    constructor
    · intro h0
      exact ρ.eq_of_zero x y h (by exact_mod_cast h0)
    · rintro rfl
      simp [ρ.self]
  · rw [dd_diff ρ x y h]
    constructor
    · intro h0
      have := K_pos ρ x
      have := K_pos ρ y
      linarith
    · rintro rfl
      exact absurd rfl h

theorem dd_symm (ρ : LevelDistance) (x y : DyckWord) : dd ρ x y = dd ρ y x := by
  by_cases h : x.semilength = y.semilength
  · rw [dd_same ρ x y h, dd_same ρ y x h.symm, ρ.symm x y h]
  · rw [dd_diff ρ x y h, dd_diff ρ y x (Ne.symm h), add_comm]

theorem K_le (ρ : LevelDistance) (x y : DyckWord) (h : x.semilength = y.semilength) :
    K ρ x ≤ ρ.dist x y + K ρ y := by
  unfold K
  rw [h]
  by_cases hxy : x = y
  · subst hxy
    simp [ρ.self]
  · have h1 : ρ.dist x y ≠ 0 := fun h0 => hxy (ρ.eq_of_zero x y h h0)
    have h2 : (1 : ℝ) ≤ ρ.dist x y := by exact_mod_cast Nat.pos_of_ne_zero h1
    have := pen_le_one x
    have := pen_pos y
    linarith

theorem dd_triangle (ρ : LevelDistance) (x y z : DyckWord) :
    dd ρ x z ≤ dd ρ x y + dd ρ y z := by
  by_cases hab : x.semilength = y.semilength
  · by_cases hbc : y.semilength = z.semilength
    · have hac : x.semilength = z.semilength := hab.trans hbc
      rw [dd_same ρ x z hac, dd_same ρ x y hab, dd_same ρ y z hbc]
      exact_mod_cast ρ.triangle x y z hab hbc
    · have hac : x.semilength ≠ z.semilength := fun h => hbc (hab.symm.trans h)
      rw [dd_diff ρ x z hac, dd_same ρ x y hab, dd_diff ρ y z hbc]
      have := K_le ρ x y hab
      have := K_pos ρ z
      linarith
  · by_cases hbc : y.semilength = z.semilength
    · have hac : x.semilength ≠ z.semilength := fun h => hab (h.trans hbc.symm)
      rw [dd_diff ρ x z hac, dd_diff ρ x y hab, dd_same ρ y z hbc]
      have := K_le ρ z y hbc.symm
      have e : ((ρ.dist y z : ℕ) : ℝ) = (ρ.dist z y : ℕ) := by rw [ρ.symm y z hbc]
      have := K_pos ρ x
      linarith
    · by_cases hac : x.semilength = z.semilength
      · rw [dd_same ρ x z hac, dd_diff ρ x y hab, dd_diff ρ y z hbc]
        have h1 := bnd_spec ρ x z hac
        have h2 : (ρ.dist x z : ℝ) ≤ bnd ρ x.semilength := by exact_mod_cast h1
        unfold K at *
        have := pen_pos x
        have := pen_pos y
        have := pen_pos z
        have : (0 : ℝ) ≤ bnd ρ y.semilength := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ bnd ρ z.semilength := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ bnd ρ x.semilength := Nat.cast_nonneg _
        linarith
      · rw [dd_diff ρ x z hac, dd_diff ρ x y hab, dd_diff ρ y z hbc]
        have := K_pos ρ y
        linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_218280.main := by
  intro ρ
  refine ⟨ZetaAux.dd ρ, ZetaAux.dd_nonneg ρ, ZetaAux.dd_zero_iff ρ, ZetaAux.dd_symm ρ,
    ZetaAux.dd_triangle ρ, fun x y h => ?_, ?_, ?_⟩
  · rw [ZetaAux.dd_same ρ x y h]
  · intro x y z hxy hyz hd
    have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
    rw [ZetaAux.dd_diff ρ x y hxy, ZetaAux.dd_diff ρ x z hxz]
    have := ZetaAux.pen_lt y z hd
    unfold ZetaAux.K
    rw [hyz]
    linarith
  · have h1 : OMA.S_mo_218280.singlePair.semilength ≠ OMA.S_mo_218280.nestedTriple.semilength := by
      decide
    have h2 : OMA.S_mo_218280.singlePair.semilength ≠ OMA.S_mo_218280.flatTriple.semilength := by
      decide
    have h3 : OMA.S_mo_218280.nestedTriple.semilength = OMA.S_mo_218280.flatTriple.semilength := by
      decide
    have h4 : OMA.S_mo_218280.depth OMA.S_mo_218280.flatTriple <
        OMA.S_mo_218280.depth OMA.S_mo_218280.nestedTriple := by
      decide
    rw [ZetaAux.dd_diff ρ _ _ h1, ZetaAux.dd_diff ρ _ _ h2]
    have := ZetaAux.pen_lt _ _ h4
    unfold ZetaAux.K
    rw [h3]
    linarith
