import OMAStatements.S_mo_462586

namespace ZetaAux

open OMA.S_mo_462586

theorem dft_conv {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) (k : ZMod p) :
    ZMod.dft (convolution f g) k = ZMod.dft f k * ZMod.dft g k := by
  simp only [ZMod.dft_apply, smul_eq_mul, convolution]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  simp only [Equiv.subRight_apply]
  have : (ZMod.stdAddChar (-(x * k)) : ℂ) =
      ZMod.stdAddChar (-(y * k)) * ZMod.stdAddChar (-((x - y) * k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [this]
  ring

theorem conv_ofReal {p : ℕ} [NeZero p] (d : ZMod p → ℝ) :
    (fun x => ((convolution d d x : ℝ) : ℂ)) = convolution (fun x => (d x : ℂ)) (fun x => (d x : ℂ)) := by
  funext x
  simp [convolution]

end ZetaAux

open OMA.S_mo_462586 in
theorem OMA.solution : type_of% @OMA.S_mo_462586.main := by
  intro p _ hp q hq
  constructor
  · rintro ⟨d, ⟨hd0, hd1⟩, hdq⟩
    refine ⟨ZMod.dft (fun x => (d x : ℂ)), ?_, ?_, ?_⟩
    · rw [ZMod.dft_apply_zero]
      have : ∑ j, (d j : ℂ) = ((∑ j, d j : ℝ) : ℂ) := by push_cast; rfl
      rw [this, hd1]; simp
    · intro k
      have h1 : (fun x => (q x : ℂ)) = convolution (fun x => (d x : ℂ)) (fun x => (d x : ℂ)) := by
        rw [← ZetaAux.conv_ofReal, ← hdq]
      rw [h1, ZetaAux.dft_conv, sq]
    · intro x
      have : ZMod.dft.symm (ZMod.dft (fun x => (d x : ℂ))) = fun x => (d x : ℂ) :=
        LinearEquiv.symm_apply_apply _ _
      rw [this]
      simp [hd0 x]
  · rintro ⟨roots, h0, hsq, hreal⟩
    set dc : ZMod p → ℂ := ZMod.dft.symm roots with hdc
    let d : ZMod p → ℝ := fun x => (dc x).re
    have hdd : ∀ x, dc x = (d x : ℂ) := fun x => Complex.ext (by simp [d]) (by simp [d, (hreal x).1])
    have hdft : ZMod.dft dc = roots := LinearEquiv.apply_symm_apply _ _
    have hdcd : dc = fun x => (d x : ℂ) := funext hdd
    refine ⟨d, ⟨fun x => (hreal x).2, ?_⟩, ?_⟩
    · have h1 : ∑ j, dc j = 1 := by
        rw [← ZMod.dft_apply_zero, hdft, h0]
      have h2 : ((∑ j, d j : ℝ) : ℂ) = 1 := by
        rw [← h1]; push_cast; exact Finset.sum_congr rfl fun j _ => (hdd j).symm
      exact_mod_cast h2
    · have h3 : ZMod.dft (fun x => ((convolution d d x : ℝ) : ℂ)) = ZMod.dft (fun x => (q x : ℂ)) := by
        funext k
        rw [ZetaAux.conv_ofReal, ZetaAux.dft_conv, ← hsq k, sq, ← hdcd, hdft]
      have h4 := LinearEquiv.injective _ h3
      funext x
      have := congrFun h4 x
      exact_mod_cast this
