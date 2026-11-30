import OMAReductions.R_Schanuel_schanuel_conjecture_R1
import Mathlib

open IntermediateField

namespace A5Sch

lemma scale_ge (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : ⌈a⁻¹⌉₊ ≤ N) : 1 ≤ (N : ℝ) * a := by
  have h1 : a⁻¹ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
    _ ≤ N * a := mul_le_mul_of_nonneg_right h1 ha.le

end A5Sch

open A5Sch in
theorem OMA.solution : OMA.R_Schanuel_schanuel_conjecture_R1.H1 := by
  intro h2 n z hz
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have hNi : ∀ i, ⌈‖z i‖⁻¹⌉₊ ≤
      1 + ∑ i, ⌈‖z i‖⁻¹⌉₊ + ∑ i, ∑ j, ⌈‖z i - z j‖⁻¹⌉₊ := by
    intro i
    have : ⌈‖z i‖⁻¹⌉₊ ≤ ∑ i, ⌈‖z i‖⁻¹⌉₊ :=
      Finset.single_le_sum (f := fun i => ⌈‖z i‖⁻¹⌉₊) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hNij : ∀ i j, ⌈‖z i - z j‖⁻¹⌉₊ ≤
      1 + ∑ i, ⌈‖z i‖⁻¹⌉₊ + ∑ i, ∑ j, ⌈‖z i - z j‖⁻¹⌉₊ := by
    intro i j
    have h1 : ⌈‖z i - z j‖⁻¹⌉₊ ≤ ∑ j, ⌈‖z i - z j‖⁻¹⌉₊ :=
      Finset.single_le_sum (f := fun j => ⌈‖z i - z j‖⁻¹⌉₊) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j, ⌈‖z i - z j‖⁻¹⌉₊ ≤ ∑ i, ∑ j, ⌈‖z i - z j‖⁻¹⌉₊ :=
      Finset.single_le_sum (f := fun i => ∑ j, ⌈‖z i - z j‖⁻¹⌉₊) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  generalize hNdef : 1 + ∑ i, ⌈‖z i‖⁻¹⌉₊ + ∑ i, ∑ j, ⌈‖z i - z j‖⁻¹⌉₊ = N at hNi hNij
  have hN1 : 1 ≤ N := by rw [← hNdef]; omega
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hwind : LinearIndependent ℚ (fun i => (N : ℂ) * z i) := by
    have := hz.units_smul (fun _ => Units.mk0 (N : ℚ) hNq)
    convert this using 1
    funext i
    simp [Units.smul_def, Rat.smul_def]
  have hwn : ∀ i, 1 ≤ ‖(fun i => (N : ℂ) * z i) i‖ := by
    intro i
    simp only [norm_mul, Complex.norm_natCast]
    exact scale_ge _ (norm_pos_iff.mpr (hz.ne_zero i)) N (hNi i)
  have hwd : ∀ i j, i ≠ j →
      1 ≤ ‖(fun i => (N : ℂ) * z i) i - (fun i => (N : ℂ) * z i) j‖ := by
    intro i j hij
    simp only [← mul_sub, norm_mul, Complex.norm_natCast]
    apply scale_ge _ _ N (hNij i j)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hz.injective h)))
  obtain ⟨t, ht, hti⟩ := h2 n (fun i => (N : ℂ) * z i) hn hwind hwn hwd
  have hle : adjoin ℚ (Set.range (fun i => (N : ℂ) * z i) ∪
      Set.range (Complex.exp ∘ (fun i => (N : ℂ) * z i))) ≤
      adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · show (N : ℂ) * z i ∈ adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))
      apply IntermediateField.mul_mem
      · exact IntermediateField.natCast_mem _ N
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    · show Complex.exp ((N : ℂ) * z i) ∈ adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))
      rw [Complex.exp_nat_mul]
      have hm : Complex.exp (z i) ∈ adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) :=
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
      exact _root_.pow_mem hm N
  have hx : AlgebraicIndependent ℚ
      (fun i => (⟨t i, hle (ht i)⟩ : adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))) :=
    AlgebraicIndependent.of_comp (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))).val hti
  have := hx.cardinalMk_le_trdeg
  simpa using this
