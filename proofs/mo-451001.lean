import OMAStatements.S_mo_451001

open OMA.S_mo_451001 MvPolynomial

namespace ZAux

def emb (n : ℕ) : (Fin n → ℝ) ≃ₜ {x : Option (Fin n) → ℝ // eval x (X none) = 0} where
  toFun x := ⟨fun o => o.elim 0 x, by simp⟩
  invFun y i := y.1 (some i)
  left_inv x := rfl
  right_inv y := by
    apply Subtype.ext
    funext o
    cases o with
    | none => simpa using y.2.symm
    | some i => rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro o
    cases o with
    | none => exact continuous_const
    | some i => exact continuous_apply i
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (continuous_apply _).comp continuous_subtype_val

noncomputable def ext (n : ℕ) (F : Fin n → MvPolynomial (Fin n) ℝ) : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ
  | none => 0
  | some i => rename some (F i)

theorem eval_ext (n : ℕ) (F : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    eval (fun o : Option (Fin n) => o.elim 0 x) (ext n F (some i)) = eval x (F i) := by
  show eval _ (rename some (F i)) = _
  rw [eval_rename]
  rfl

theorem solves_iff (n : ℕ) (F : Fin n → MvPolynomial (Fin n) ℝ) (J : Set ℝ)
    (γ : ℝ → Fin n → ℝ) :
    solves F J γ ↔ solves (ext n F) J (fun t => ((emb n) (γ t)).val) := by
  constructor
  · intro h t ht o
    cases o with
    | none =>
      show HasDerivWithinAt (fun _ => (0:ℝ)) (eval _ 0) J t
      simpa using hasDerivWithinAt_const t J (0:ℝ)
    | some i =>
      have := h t ht i
      show HasDerivWithinAt (fun s => γ s i) (eval (fun o : Option (Fin n) => o.elim 0 (γ t)) (ext n F (some i))) J t
      rw [eval_ext]
      exact this
  · intro h t ht i
    have := h t ht (some i)
    have e1 : eval (fun o : Option (Fin n) => o.elim 0 (γ t)) (ext n F (some i)) = eval (γ t) (F i) :=
      eval_ext n F (γ t) i
    exact e1 ▸ this

end ZAux

theorem OMA.solution : type_of% @OMA.S_mo_451001.main := by
  intro n F
  refine ⟨ZAux.ext n F, X none, ZAux.emb n, X_ne_zero _, fun J γ => ⟨ZAux.solves_iff n F J γ, ?_⟩⟩
  rw [Homeomorph.image_closure, Set.image_image]
