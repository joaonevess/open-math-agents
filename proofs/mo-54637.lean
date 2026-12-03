import OMAStatements.S_mo_54637

namespace ZetaAux
open OMA.S_mo_54637

lemma mass_nonneg {A : Type} [Fintype A] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset A) :
    0 ≤ mass p s :=
  mul_nonneg (pow_nonneg (sub_nonneg.2 hp1) _) (pow_nonneg hp0 _)

lemma acc_eq {A : Type} [Fintype A] (p : ℝ) (draw : Finset A → Graph) (s : Finset A)
    (h : (draw s).2.Connected) : acceptedMass p draw s = mass p s := by
  simp [acceptedMass, h]

lemma acc_eq_zero {A : Type} [Fintype A] (p : ℝ) (draw : Finset A → Graph) (s : Finset A)
    (h : ¬ (draw s).2.Connected) : acceptedMass p draw s = 0 := by
  simp [acceptedMass, h]

lemma acc_nonneg {A : Type} [Fintype A] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (draw : Finset A → Graph) (s : Finset A) : 0 ≤ acceptedMass p draw s := by
  by_cases h : (draw s).2.Connected
  · rw [acc_eq p draw s h]; exact mass_nonneg p hp0 hp1 s
  · rw [acc_eq_zero p draw s h]

lemma cond_gen {A : Type} [Fintype A] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (draw : Finset A → Graph) (hfin : ∀ s, Finite (draw s).1) (I : Invariant) (f g : ℕ → ℝ)
    (hI : ∀ H : Graph, Finite H.1 → H.2.Connected → f (vertices H) + g (edges H) ≤ I.val H) :
    conditioning p draw I f g := by
  unfold conditioning
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hZ s hs
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => acc_nonneg p hp0 hp1 draw s)).1 hZ s (Finset.mem_univ s)
    rwa [acc_eq p draw s hs] at h0
  · intro hZ
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.sum_div]
      exact div_self hZ.ne'
    · intro s hs
      by_contra hc
      rw [acc_eq_zero p draw s hc] at hs
      simp at hs
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      by_cases hc : (draw s).2.Connected
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hI _ (hfin s) hc)
          (div_nonneg (acc_nonneg p hp0 hp1 draw s) hZ.le)
      · rw [acc_eq_zero p draw s hc]
        simp

end ZetaAux

open OMA.S_mo_54637 in
theorem OMA.solution : type_of% @OMA.S_mo_54637.main := by
  intro V _ G _ p hp0 hp1 I f g hI
  exact ⟨ZetaAux.cond_gen p hp0 hp1 _ (fun s => inferInstanceAs (Finite s)) I f g hI,
    ZetaAux.cond_gen p hp0 hp1 _ (fun s => inferInstanceAs (Finite V)) I f g hI⟩
