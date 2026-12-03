import OMAStatements.S_mo_73538

open OMA.S_mo_73538

namespace ZetaAux73538

theorem eval_line (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    (linePolynomial p x v).eval t = MvPolynomial.eval (fun i => x i + t * v i) p := by
  unfold linePolynomial
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) p
  have h1 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext; simp
  rw [h1] at h
  simp only [Polynomial.coe_evalRingHom] at h
  rw [h, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
  congr 1
  funext i
  simp
  ring

theorem convex_line (q : Polynomial ℝ) (h : ∀ t, 0 ≤ q.derivative.derivative.eval t) :
    ConvexOn ℝ Set.univ (fun t => q.eval t) := by
  apply convexOn_univ_of_deriv2_nonneg
  · exact q.differentiable
  · have : deriv (fun t => q.eval t) = fun t => q.derivative.eval t := by
      funext t; exact Polynomial.deriv q
    rw [this]
    exact q.derivative.differentiable
  · intro t
    have : deriv (fun t => q.eval t) = fun t => q.derivative.eval t := by
      funext t; exact Polynomial.deriv q
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
    rw [this]
    rw [Polynomial.deriv]
    exact h t

theorem main_aux : ∀ p : MvPolynomial (Fin 3) ℝ,
    (∀ (x v : Fin 3 → ℝ) (t : ℝ), 0 ≤ (linePolynomial p x v).derivative.derivative.eval t) →
    ∀ a : ℝ, Convex ℝ {x : Fin 3 → ℝ | MvPolynomial.eval x p ≤ a} := by
  intro p hp a x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hc := convex_line (linePolynomial p x (y - x)) (hp x (y - x))
  have h0 := eval_line p x (y - x) 0
  have h1 := eval_line p x (y - x) 1
  have hxx : (fun i => x i + (0:ℝ) * (y - x) i) = x := by funext i; simp
  have hyy : (fun i => x i + (1:ℝ) * (y - x) i) = y := by funext i; simp
  rw [hxx] at h0
  rw [hyy] at h1
  have key := hc.2 (Set.mem_univ 0) (Set.mem_univ 1) hs ht hst
  simp only [smul_eq_mul] at key
  have e : s * 0 + t * 1 = t := by ring
  rw [e] at key
  have ht' := eval_line p x (y - x) t
  have hpt : (fun i => x i + t * (y - x) i) = s • x + t • y := by
    funext i
    have : s = 1 - t := by linarith
    subst this
    simp; ring
  rw [hpt] at ht'
  rw [ht', h0, h1] at key
  have h3 := mul_le_mul_of_nonneg_left hx hs
  have h4 := mul_le_mul_of_nonneg_left hy ht
  have h5 : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  linarith

end ZetaAux73538

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := ZetaAux73538.main_aux
