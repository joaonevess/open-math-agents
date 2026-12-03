import OMAStatements.S_mo_355197

namespace ZetaAux355197

open LieAlgebra.SpecialLinear

abbrev S := sl (Fin 2) ℂ

def mk (a b c : ℂ) : S :=
  ⟨!![a, b; c, -a], by
    show Matrix.trace (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace_fin_two]⟩

theorem mk_val (a b c : ℂ) : (mk a b c).val = !![a, b; c, -a] := rfl

theorem trace_zero (X : S) : X.val 0 0 + X.val 1 1 = 0 := by
  have h : Matrix.trace (X.val : Matrix (Fin 2) (Fin 2) ℂ) = 0 := X.2
  simpa [Matrix.trace_fin_two] using h

theorem decomp (X : S) :
    X = (X.val 0 0) • mk 1 0 0 + (X.val 0 1) • mk 0 1 0 + (X.val 1 0) • mk 0 0 1 := by
  apply Subtype.ext
  have h := trace_zero X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk_val] <;> linear_combination h

theorem entry (A B : S) (i j : Fin 2) :
    (⁅A, B⁆ : S).val i j = (A.val * B.val - B.val * A.val) i j := by
  rw [sl_bracket]

theorem sol (u v w : S) (eEF : ⁅u, mk 0 0 1⁆ + ⁅mk 0 1 0, v⁆ = 0)
    (eHE : ⁅w, mk 0 1 0⁆ + ⁅mk 1 0 0, u⁆ = 0) (eHF : ⁅w, mk 0 0 1⁆ + ⁅mk 1 0 0, v⁆ = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have tu := trace_zero u
  have tv := trace_zero v
  have tw := trace_zero w
  have f1 : ∀ i j, (⁅u, mk 0 0 1⁆ : S).val i j + (⁅mk 0 1 0, v⁆ : S).val i j = 0 := by
    intro i j
    have := congrArg (fun z : S => z.val i j) eEF
    simpa using this
  have f2 : ∀ i j, (⁅w, mk 0 1 0⁆ : S).val i j + (⁅mk 1 0 0, u⁆ : S).val i j = 0 := by
    intro i j
    have := congrArg (fun z : S => z.val i j) eHE
    simpa using this
  have f3 : ∀ i j, (⁅w, mk 0 0 1⁆ : S).val i j + (⁅mk 1 0 0, v⁆ : S).val i j = 0 := by
    intro i j
    have := congrArg (fun z : S => z.val i j) eHF
    simpa using this
  simp only [entry, mk_val, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at f1 f2 f3
  have a1 := f1 0 0
  have a2 := f1 0 1
  have a3 := f1 1 0
  have a4 := f1 1 1
  have b1 := f2 0 0
  have b2 := f2 0 1
  have b3 := f2 1 0
  have b4 := f2 1 1
  have c1 := f3 0 0
  have c2 := f3 0 1
  have c3 := f3 1 0
  have c4 := f3 1 1
  simp at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  have hz : ∀ X : S, X.val 0 0 = 0 → X.val 0 1 = 0 → X.val 1 0 = 0 → X.val 1 1 = 0 → X = 0 := by
    intro X h1 h2 h3 h4
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simpa
  have u00 : u.val 0 0 = 0 := by linear_combination (1/2) * tu - (1/2) * a3
  have u11 : u.val 1 1 = 0 := by linear_combination tu - u00
  have u01 : u.val 0 1 = 0 := by linear_combination (1/2) * a1 + (1/4) * b2 + (1/4) * c3
  have u10 : u.val 1 0 = 0 := by linear_combination (-1/2) * b3
  have v10 : v.val 1 0 = 0 := by linear_combination a1 - u01
  have v00 : v.val 0 0 = 0 := by linear_combination (1/2) * tv - (1/2) * a2
  have v11 : v.val 1 1 = 0 := by linear_combination tv - v00
  have v01 : v.val 0 1 = 0 := c2
  have w10 : w.val 1 0 = 0 := b1
  have w01 : w.val 0 1 = 0 := c1
  have w00 : w.val 0 0 = 0 := by linear_combination (1/2) * tw + (1/2) * b2 - u01
  have w11 : w.val 1 1 = 0 := by linear_combination tw - w00
  exact ⟨hz u u00 u01 u10 u11, hz v v00 v01 v10 v11, hz w w00 w01 w10 w11⟩

theorem key (α : S →ₗ[ℂ] S) (hα : ∀ X Y : S, ⁅α X, Y⁆ + ⁅X, α Y⁆ = 0) : α = 0 := by
  obtain ⟨hu, hv, hw⟩ := sol (α (mk 0 1 0)) (α (mk 0 0 1)) (α (mk 1 0 0))
    (hα (mk 0 1 0) (mk 0 0 1)) (hα (mk 1 0 0) (mk 0 1 0)) (hα (mk 1 0 0) (mk 0 0 1))
  apply LinearMap.ext
  intro X
  calc α X = α ((X.val 0 0) • mk 1 0 0 + (X.val 0 1) • mk 0 1 0 + (X.val 1 0) • mk 0 0 1) :=
        congrArg α (decomp X)
    _ = 0 := by simp [hu, hv, hw]

end ZetaAux355197

theorem OMA.solution : type_of% @OMA.S_mo_355197.main := by
  intro α hα
  exact ZetaAux355197.key α hα
