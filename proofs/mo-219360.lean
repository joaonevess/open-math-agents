import OMAStatements.S_mo_219360

open OMA.S_mo_219360

theorem OMA.solution : type_of% @OMA.S_mo_219360.main := by
  intro R S _ _ _ _ A I J
  have h1 : ∀ D : Ideal S, D ≤ I ↔ ∀ x ∈ D, x ∈ A := by
    intro D
    constructor
    · intro h x hx
      have : x * 1 ∈ LinearMap.range (Algebra.linearMap R S) := h hx 1
      rw [mul_one] at this
      exact this
    · intro h x hx t
      exact h (x * t) (D.mul_mem_right t hx)
  have h2 : J = Module.annihilator R (S ⧸ A) := by
    ext r
    rw [Module.mem_annihilator]
    constructor
    · intro hr m
      induction m using Submodule.Quotient.induction_on with
      | H t =>
        have := hr t
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
        exact this
    · intro hr t
      have := hr (Submodule.Quotient.mk t)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def] at this
      exact this
  refine ⟨h1, h2, ?_⟩
  rw [h2, Module.support_eq_zeroLocus]
