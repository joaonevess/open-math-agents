import OMAStatements.S_mo_35387

open ZMod

theorem OMA.solution : type_of% @OMA.S_mo_35387.main := by
  intro N _ ι signal a b k
  have hstar : ∀ x : ZMod N, star (ZMod.stdAddChar (-x) : ℂ) = ZMod.stdAddChar x := by
    intro x
    have := AddChar.map_neg_eq_conj (ZMod.stdAddChar : AddChar (ZMod N) ℂ) (-x)
    rw [neg_neg] at this
    rw [this]
    rfl
  have hL : ZMod.dft (fun lag : ZMod N => ∑ t : ZMod N, signal (t + lag) a * star (signal t b)) k
      = ∑ t : ZMod N, ∑ u : ZMod N, (ZMod.stdAddChar (-(u * k)) : ℂ) * ZMod.stdAddChar (t * k) *
          (signal u a * star (signal t b)) := by
    rw [ZMod.dft_apply]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Equiv.sum_comp (Equiv.addLeft t) (fun u => (ZMod.stdAddChar (-(u * k)) : ℂ) * ZMod.stdAddChar (t * k) *
          (signal u a * star (signal t b)))]
    refine Finset.sum_congr rfl (fun lag _ => ?_)
    simp only [Equiv.coe_addLeft]
    have : (ZMod.stdAddChar (-(lag * k)) : ℂ) = ZMod.stdAddChar (-((t + lag) * k)) * ZMod.stdAddChar (t * k) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [this]
  have hR : ZMod.dft signal k a * star (ZMod.dft signal k b)
      = ∑ t : ZMod N, ∑ u : ZMod N, (ZMod.stdAddChar (-(u * k)) : ℂ) * ZMod.stdAddChar (t * k) *
          (signal u a * star (signal t b)) := by
    rw [ZMod.dft_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', hstar]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun u _ => ?_))
    ring
  rw [hL, hR]
