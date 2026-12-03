import OMAStatements.S_mo_293113

namespace ZetaAux293113

open OMA.S_mo_293113

noncomputable def u2 : Matrix (Fin 2) (Fin 2) ℂ := !![(3 / 5 : ℂ), -(4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)]

noncomputable def u3 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I; (4 / 5 : ℂ) * Complex.I, (3 / 5 : ℂ)]

theorem u2_mem : u2 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff, map_div₀, map_ofNat, map_mul, map_neg, Complex.conj_I] <;> norm_num
  · simp [u2, Matrix.det_fin_two]
    norm_num

theorem u3_mem : u3 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff, map_div₀, map_ofNat, map_mul, map_neg, Complex.conj_I] <;> norm_num
  · simp [u3, Matrix.det_fin_two, Complex.ext_iff]
    norm_num

theorem sum_E : (OMA.S_mo_293113.E 0 + OMA.S_mo_293113.E 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_293113.E, Matrix.single_apply, Matrix.one_apply]

theorem part1 (N : ℕ) (hN : N ≤ 2) (g : Fin N → SU2) :
    Module.finrank ℂ (Submodule.span ℂ (ops g)) < 4 := by
  let b : Option (Fin N) → Matrix (Fin 2) (Fin 2) ℂ := fun o =>
    match o with
    | none => 1
    | some α => (g α : Matrix (Fin 2) (Fin 2) ℂ) * E 0 * star (g α : Matrix (Fin 2) (Fin 2) ℂ)
  have hsub : Submodule.span ℂ (ops g) ≤ Submodule.span ℂ (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, α⟩, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨some α, rfl⟩
    · have hg : (g α : Matrix (Fin 2) (Fin 2) ℂ) * star (g α : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (g α).2).1
      have hE1 : E 1 = 1 - E 0 := by rw [← sum_E]; abel
      have : (g α : Matrix (Fin 2) (Fin 2) ℂ) * E 1 * star (g α : Matrix (Fin 2) (Fin 2) ℂ) =
          1 - (g α : Matrix (Fin 2) (Fin 2) ℂ) * E 0 * star (g α : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hE1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hg]
      show _ ∈ _
      simp only [Fin.mk_one]
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨none, rfl⟩) (Submodule.subset_span ⟨some α, rfl⟩)
  calc Module.finrank ℂ (Submodule.span ℂ (ops g))
      ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range b)) := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Option (Fin N)) := finrank_range_le_card b
    _ = N + 1 := by simp
    _ < 4 := by omega

noncomputable def G : Fin 3 → SU2 := ![⟨1, Submonoid.one_mem _⟩, ⟨u2, u2_mem⟩, ⟨u3, u3_mem⟩]

theorem G0 : (G 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
theorem G1 : (G 1 : Matrix (Fin 2) (Fin 2) ℂ) = u2 := rfl
theorem G2 : (G 2 : Matrix (Fin 2) (Fin 2) ℂ) = u3 := rfl

theorem E0m : E 0 = !![(1 : ℂ), 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply]

theorem E1m : E 1 = !![(0 : ℂ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply]

theorem part2 : Module.finrank ℂ (Submodule.span ℂ (ops G)) = 4 := by
  set W := Submodule.span ℂ (ops G) with hW
  have mem : ∀ (i : Fin 2) (α : Fin 3), (G α : Matrix (Fin 2) (Fin 2) ℂ) * E i *
      star (G α : Matrix (Fin 2) (Fin 2) ℂ) ∈ W :=
    fun i α => Submodule.subset_span ⟨(i, α), rfl⟩
  have h0 : E 0 ∈ W := by simpa [G0] using mem 0 0
  have h1 : E 1 ∈ W := by simpa [G0] using mem 1 0
  have h2 := mem 0 1
  have h3 := mem 0 2
  rw [G1] at h2
  rw [G2] at h3
  have hu2s : star u2 = !![(3 / 5 : ℂ), (4 / 5 : ℂ); -(4 / 5 : ℂ), (3 / 5 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2, Matrix.star_apply, Complex.ext_iff, map_div₀, map_ofNat]
  have hu3s : star u3 =
      !![(3 / 5 : ℂ), -(4 / 5 : ℂ) * Complex.I; -(4 / 5 : ℂ) * Complex.I, (3 / 5 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u3, Matrix.star_apply, Complex.ext_iff, map_div₀, map_ofNat]
  have hS : (Matrix.single 0 1 1 + Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (25 / 12 : ℂ) • (u2 * E 0 * star u2 - (9 / 25 : ℂ) • E 0 - (16 / 25 : ℂ) • E 1) := by
    rw [hu2s, E0m, E1m]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2, Matrix.mul_fin_two, Matrix.single_apply, Complex.ext_iff] <;> norm_num
  have hA : (Matrix.single 0 1 1 - Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((25 / 12 : ℂ) * Complex.I) • (u3 * E 0 * star u3 - (9 / 25 : ℂ) • E 0 - (16 / 25 : ℂ) • E 1) := by
    rw [hu3s, E0m, E1m]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u3, Matrix.mul_fin_two, Matrix.single_apply, Complex.ext_iff] <;> norm_num
  have hSm : (Matrix.single 0 1 1 + Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ W := by
    rw [hS]
    exact W.smul_mem _ (W.sub_mem (W.sub_mem h2 (W.smul_mem _ h0)) (W.smul_mem _ h1))
  have hAm : (Matrix.single 0 1 1 - Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ W := by
    rw [hA]
    exact W.smul_mem _ (W.sub_mem (W.sub_mem h3 (W.smul_mem _ h0)) (W.smul_mem _ h1))
  have h01 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ W := by
    have : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (1 / 2 : ℂ) • ((Matrix.single 0 1 1 + Matrix.single 1 0 1) +
          (Matrix.single 0 1 1 - Matrix.single 1 0 1)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply] <;> ring
    rw [this]
    exact W.smul_mem _ (W.add_mem hSm hAm)
  have h10 : (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ W := by
    have : (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (1 / 2 : ℂ) • ((Matrix.single 0 1 1 + Matrix.single 1 0 1) -
          (Matrix.single 0 1 1 - Matrix.single 1 0 1)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply] <;> ring
    rw [this]
    exact W.smul_mem _ (W.sub_mem hSm hAm)
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro M _
    have : M = M 0 0 • E 0 + M 1 1 • E 1 + M 0 1 • Matrix.single 0 1 1 + M 1 0 • Matrix.single 1 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply]
    rw [this]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)) (W.smul_mem _ h01))
      (W.smul_mem _ h10)
  rw [htop, finrank_top, Module.finrank_matrix]
  simp

end ZetaAux293113

theorem OMA.solution : type_of% @OMA.S_mo_293113.main := by
  exact ⟨fun N hN g => ZetaAux293113.part1 N hN g, ZetaAux293113.G, ZetaAux293113.part2⟩
