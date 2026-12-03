import OMAStatements.S_mo_234864

open scoped MatrixOrder ComplexOrder

namespace ZetaAux

open Polynomial

theorem trace_cfc_eq {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← mul_assoc]
  simp [Matrix.trace_diagonal]

theorem eig_diag {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hA : (Matrix.diagonal (fun i => (p i : ℂ))).IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hA.eigenvalues i) = ∑ i, g (p i) := by
  have h1 := hA.charpoly_cfc_eq (fun x => x)
  have h2 : cfc (fun x : ℝ => x) (Matrix.diagonal (fun i => (p i : ℂ))) =
      Matrix.diagonal (fun i => (p i : ℂ)) := cfc_id' ℝ _
  rw [h2, Matrix.charpoly_diagonal] at h1
  have e2 : ∀ e : ι → ℂ, (Finset.univ.val.map (fun i => (X - C (e i) : ℂ[X]))).prod.roots =
      Finset.univ.val.map e := by
    intro e
    have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map e)
    rw [Multiset.map_map] at this
    exact this
  have h3 : (Finset.univ.val.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) =
      Finset.univ.val.map (fun i => (p i : ℂ)) := by
    have e1 := congrArg Polynomial.roots h1
    simp only [Finset.prod_eq_multiset_prod] at e1
    rw [e2, e2] at e1
    exact e1.symm
  have h4 : (Finset.univ.val.map hA.eigenvalues) = Finset.univ.val.map p := by
    apply Multiset.map_injective Complex.ofReal_injective
    rw [Multiset.map_map, Multiset.map_map]
    exact h3
  have h5 : ((Finset.univ.val.map hA.eigenvalues).map g).sum =
      ((Finset.univ.val.map p).map g).sum := by rw [h4]
  rw [Multiset.map_map, Multiset.map_map] at h5
  exact h5

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_234864.main := by
  intro ι _ _ p hp h1 α hα
  have hpsd : (Matrix.diagonal (fun i => (p i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hp i
  refine ⟨Matrix.diagonal (fun i => (p i : ℂ)), hpsd, ?_, ?_⟩
  · rw [Matrix.trace_diagonal]
    exact_mod_cast h1
  · have hH := hpsd.isHermitian
    have hnn : 0 ≤ Matrix.diagonal (fun i => (p i : ℂ)) := Matrix.nonneg_iff_posSemidef.2 hpsd
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hnn, ZetaAux.trace_cfc_eq _ hH,
      ← Complex.ofReal_sum, ZetaAux.eig_diag p hH (fun x => x ^ α)]
