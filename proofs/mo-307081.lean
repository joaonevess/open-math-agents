import OMAStatements.S_mo_307081

namespace ZetaAux

open Polynomial OMA.S_mo_307081

lemma coeff_gen (p : ℕ) (s : Finset (Fin p)) (i : Fin p) :
    (genPoly p s).coeff i.val = if i ∈ s then 1 else 0 := by
  unfold genPoly
  simp only [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  simp [Finset.sum_ite_eq]

lemma natDegree_gen_le (p : ℕ) (s : Finset (Fin p)) : (genPoly p s).natDegree ≤ p - 1 := by
  unfold genPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_X_pow]
  have := i.isLt
  omega

lemma eval_gen (p : ℕ) (s : Finset (Fin p)) : (genPoly p s).eval 1 = (s.card : ℚ) := by
  simp [genPoly, eval_finsetSum]

end ZetaAux

open Polynomial OMA.S_mo_307081 in
theorem OMA.solution : type_of% @OMA.S_mo_307081.main := by
  intro p n hp hodd X Y hX hY hXY
  have hp2 : 2 ≤ p := hp.two_le
  have hq0 : genPoly p X - genPoly p Y ≠ 0 := by
    intro h0
    apply hXY
    ext i
    have h1 := congrArg (fun r => r.coeff i.val) h0
    simp only [coeff_sub, ZetaAux.coeff_gen, coeff_zero] at h1
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp_all
  have hroot : (genPoly p X - genPoly p Y).IsRoot 1 := by
    simp [IsRoot, eval_sub, ZetaAux.eval_gen, hX, hY]
  refine ⟨(rootMultiplicity_pos hq0).2 hroot, ?_⟩
  have hdeg : (genPoly p X - genPoly p Y).natDegree ≤ p - 1 :=
    (natDegree_sub_le_of_le (ZetaAux.natDegree_gen_le p X) (ZetaAux.natDegree_gen_le p Y)).trans_eq
      (max_self _)
  have hle : (genPoly p X - genPoly p Y).rootMultiplicity 1 ≤ p - 1 := by
    rw [rootMultiplicity_le_iff hq0]
    intro hdvd
    have := natDegree_le_of_dvd hdvd hq0
    rw [natDegree_pow, natDegree_X_sub_C] at this
    omega
  omega
