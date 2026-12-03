import OMAStatements.S_mo_325896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  intro k _ _ p _ _ relation J
  let a : Polynomial k := -(Polynomial.X ^ p)
  let φ : Polynomial (Polynomial k) →ₐ[k] Polynomial k :=
    (Polynomial.aeval a : Polynomial (Polynomial k) →ₐ[Polynomial k] Polynomial k).restrictScalars k
  have hsurj : Function.Surjective φ := by
    intro q
    exact ⟨Polynomial.C q, by simp [φ]⟩
  have hker : J = RingHom.ker φ := by
    have h1 : RingHom.ker φ = RingHom.ker (Polynomial.evalRingHom a) := by
      ext x
      simp [φ, RingHom.mem_ker, Polynomial.coe_aeval_eq_eval]
    rw [h1, Polynomial.ker_evalRingHom]
    have : relation = Polynomial.X - Polynomial.C a := by
      simp only [relation, a, sub_eq_add_neg, Polynomial.C_neg, neg_neg, Polynomial.C_pow]
      ring
    simp only [J, this]
  refine ⟨(Ideal.quotientEquivAlgOfEq k hker).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj), ?_, ?_⟩
  · simp [φ, a]
  · simp [φ, a]
