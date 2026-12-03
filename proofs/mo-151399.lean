import OMAStatements.S_mo_151399

namespace ZetaAux151399

open OMA.S_mo_151399

lemma inc_sum {n : ℕ} (t : Finset (Finset (Fin n))) (v : Fin n) :
    (∑ e ∈ t, incidence e) v = (t.filter fun e => v ∈ e).card := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp [incidence]

end ZetaAux151399

theorem OMA.solution : type_of% @OMA.S_mo_151399.main := by
  classical
  intro n r
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  rw [MvPolynomial.coeff_sum, Finset.card_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  have : (∑ e ∈ t, OMA.S_mo_151399.incidence e = Finsupp.equivFunOnFinite.symm (fun _ : Fin n => r)) ↔
      ∀ v : Fin n, (t.filter fun e => v ∈ e).card = r := by
    rw [Finsupp.ext_iff]
    refine forall_congr' (fun v => ?_)
    rw [ZetaAux151399.inc_sum]
    simp
  simp only [this]
