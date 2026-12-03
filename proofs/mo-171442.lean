import OMAStatements.S_mo_171442

namespace ZetaAux

lemma key (b : ℝ → ℝ) (hc : Continuous b) (hm : Monotone b) (s r : ℝ) :
    b s * (r - s) ≤ ∫ u in s..r, b u := by
  rcases le_total s r with h | h
  · have := intervalIntegral.integral_mono_on h (f := fun _ => b s) (g := b)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) (hc.intervalIntegrable s r) (fun u hu => hm hu.1)
    simpa [mul_comm] using this
  · have := intervalIntegral.integral_mono_on h (f := b) (g := fun _ => b s)
      (hc.intervalIntegrable r s) (intervalIntegrable_const (μ := MeasureTheory.volume)) (fun u hu => hm hu.2)
    rw [intervalIntegral.integral_symm r s]
    simp at this
    nlinarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_171442.main := by
  intro b hc hm _ s
  have hbound : ∀ r : ℝ, b s * r - OMA.S_mo_171442.Psi b r ≤ b s * s - OMA.S_mo_171442.Psi b s := by
    intro r
    have h1 : OMA.S_mo_171442.Psi b r - OMA.S_mo_171442.Psi b s = ∫ u in s..r, b u := by
      unfold OMA.S_mo_171442.Psi
      exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 r) (hc.intervalIntegrable 0 s)
    have := ZetaAux.key b hc hm s r
    linarith
  have hsup : OMA.S_mo_171442.PsiStar b (b s) = b s * s - OMA.S_mo_171442.Psi b s := by
    unfold OMA.S_mo_171442.PsiStar
    apply le_antisymm
    · exact ciSup_le hbound
    · exact le_ciSup (f := fun r => b s * r - OMA.S_mo_171442.Psi b r)
        ⟨b s * s - OMA.S_mo_171442.Psi b s, by rintro _ ⟨r, rfl⟩; exact hbound r⟩ s
  rw [hsup]
  ring
