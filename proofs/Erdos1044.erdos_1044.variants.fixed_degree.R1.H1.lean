import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1

open Polynomial

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1.H1 := by
  intro n hn
  refine ⟨X ^ n - 1, ?_, ?_, rfl⟩
  · have hprim := Complex.isPrimitiveRoot_exp n hn.ne'
    have hcard := hprim.card_nthRootsFinset
    set s := Polynomial.nthRootsFinset n (1 : ℂ) with hs
    let e : s ≃ Fin n := s.equivFinOfCardEq hcard
    refine ⟨n, hn, fun i => ((e.symm i : s) : ℂ), ?_, ?_⟩
    · intro i
      have hmem : ((e.symm i : s) : ℂ) ^ n = 1 := (Polynomial.mem_nthRootsFinset hn 1).1 (e.symm i).2
      show ‖((e.symm i : s) : ℂ)‖ ≤ 1
      exact (Complex.norm_eq_one_of_pow_eq_one hmem hn.ne').le
    · rw [Polynomial.X_pow_sub_one_eq_prod hn hprim]
      rw [Equiv.prod_comp e.symm (fun x : s => (X - C (x : ℂ)))]
      exact (Finset.prod_coe_sort s (fun x => X - C x)).symm
  · have : (X ^ n - 1 : ℂ[X]) = X ^ n - C 1 := by simp
    rw [this, Polynomial.natDegree_X_pow_sub_C]
