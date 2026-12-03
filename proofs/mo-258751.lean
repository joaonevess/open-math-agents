import OMAStatements.S_mo_258751

namespace ZetaAux

open OMA.S_mo_258751

def e : QuaternionGroup 2 → ℕ
  | QuaternionGroup.a k => k.val % 2
  | QuaternionGroup.xa k => k.val % 2

theorem e_mul : ∀ g h : QuaternionGroup 2, e (g * h) = (e g + e h) % 2 := by decide

noncomputable def m1 : SU2 := A ^ 2

theorem m1_val : (m1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have : (m1 : Matrix (Fin 2) (Fin 2) ℂ) = (A : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 := rfl
  rw [this, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]

theorem m1_central (u : SU2) : u * m1 = m1 * u := by
  apply Subtype.ext
  show (u : Matrix (Fin 2) (Fin 2) ℂ) * (m1 : Matrix (Fin 2) (Fin 2) ℂ) =
    (m1 : Matrix (Fin 2) (Fin 2) ℂ) * (u : Matrix (Fin 2) (Fin 2) ℂ)
  rw [m1_val]
  simp

theorem m1_sq : m1 ^ 2 = 1 := by
  apply Subtype.ext
  show ((m1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 1
  rw [m1_val, pow_two]
  simp

theorem m1_ne_one : m1 ≠ 1 := by
  intro h
  have := congrArg (fun u : SU2 => (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp only [m1_val] at this
  norm_num [Matrix.one_apply] at this

noncomputable def psi : QuaternionGroup 2 →* SU2 :=
  MonoidHom.mk' (fun g => m1 ^ e g) (by
    intro g h
    rw [e_mul, ← pow_add, pow_eq_pow_mod (e g + e h) m1_sq])

theorem conj_ex : ∃ C : SU2, C * A = X * C := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 2 * t ^ 2 = 1 := ⟨Real.sqrt 2 / 2, by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  refine ⟨⟨!![(t : ℂ), (t : ℂ) * Complex.I; (t : ℂ) * Complex.I, (t : ℂ)], ?_⟩, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;>
        nlinarith [ht]
    · simp [Matrix.det_fin_two, Complex.ext_iff]
      nlinarith [ht]
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, X, mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258751.main) := by
  intro h
  obtain ⟨φ, -, hφ⟩ := h ZetaAux.psi
  obtain ⟨C, hC⟩ := ZetaAux.conj_ex
  have h1 := hφ (QuaternionGroup.a 1)
  have h2 := hφ (QuaternionGroup.xa 0)
  have hv : (1 : ZMod (2 * 2)).val = 1 := by decide
  have hA : φ OMA.S_mo_258751.A = ZetaAux.m1 := by
    have e1 : ZetaAux.psi (QuaternionGroup.a 1) = ZetaAux.m1 := by
      show ZetaAux.m1 ^ (ZetaAux.e (QuaternionGroup.a 1)) = _
      simp [ZetaAux.e, hv]
    rw [e1] at h1
    simp only [OMA.S_mo_258751.iota, hv, pow_one] at h1
    exact h1.symm
  have hX : φ OMA.S_mo_258751.X = 1 := by
    have e2 : ZetaAux.psi (QuaternionGroup.xa 0) = 1 := by
      show ZetaAux.m1 ^ (ZetaAux.e (QuaternionGroup.xa 0)) = _
      simp [ZetaAux.e]
    rw [e2] at h2
    simp only [OMA.S_mo_258751.iota, ZMod.val_zero, pow_zero, mul_one] at h2
    exact h2.symm
  have h3 : φ C * ZetaAux.m1 = φ C := by
    have := congrArg φ hC
    rw [map_mul, map_mul, hA, hX, one_mul] at this
    exact this
  have h6 : ZetaAux.m1 * φ C = 1 * φ C := by
    rw [← ZetaAux.m1_central, h3, one_mul]
  exact ZetaAux.m1_ne_one (mul_right_cancel h6)
