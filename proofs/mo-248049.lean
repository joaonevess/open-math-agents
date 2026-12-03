import OMAStatements.S_mo_248049


namespace ZA248049
open OMA.S_mo_248049 Finset

lemma binary_and (x y : Bool) : binary (x && y) = binary x * binary y := by
  cases x <;> cases y <;> simp [binary]

lemma feas_iff {m : ℕ} (z : Fin m → Bool) (w : Fin m → Fin m → Bool) :
    feasible (m := m) z w ↔ ∀ i j, w i j = (z i && z j) := by
  unfold feasible
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  generalize z i = x
  generalize z j = y
  generalize w i j = u
  cases x <;> cases y <;> cases u <;> simp [binary]

lemma lin_eq {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) (w : Fin m → Fin m → Bool)
    (h : feasible (m := m) z w) : linear a w = quadratic a z := by
  unfold linear quadratic
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [(feas_iff z w).mp h i j, binary_and, mul_assoc]

def zw {m : ℕ} (z : Fin m → Bool) : Fin m → Fin m → Bool := fun i j => z i && z j

lemma feas_zw {m : ℕ} (z : Fin m → Bool) : feasible (m := m) z (zw z) :=
  (feas_iff z (zw z)).mpr (fun _ _ => rfl)

end ZA248049

open ZA248049 OMA.S_mo_248049 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  intro m a b _ha _hb h₀
  refine ⟨fun z w => feas_iff z w, ?_⟩
  classical
  obtain ⟨z0, hz0⟩ := h₀
  have hne : (univ.filter fun z : Fin m → Bool => 0 < quadratic a z ∧ 0 < quadratic b z).Nonempty :=
    ⟨z0, by simpa using hz0⟩
  obtain ⟨zo, hzo, hmax⟩ := Finset.exists_max_image _ (fun z => quadratic a z / quadratic b z) hne
  simp only [mem_filter, mem_univ, true_and] at hzo hmax
  refine ⟨zo, hzo, ?_⟩
  intro optimum t
  have hopt : optimum = quadratic a zo / quadratic b zo := rfl
  have hqa : quadratic a zo = optimum * quadratic b zo := by
    rw [hopt]; field_simp [hzo.2.ne']
  constructor
  · constructor
    · intro ht
      refine ⟨zo, zw zo, feas_zw zo, ?_, ?_, ?_⟩
      · rw [lin_eq a zo _ (feas_zw zo)]; exact hzo.1
      · rw [lin_eq b zo _ (feas_zw zo)]; exact hzo.2
      · rw [lin_eq a zo _ (feas_zw zo), lin_eq b zo _ (feas_zw zo), hqa]
        nlinarith [hzo.2]
    · rintro ⟨z, w, hf, hpa, hpb, hpos⟩
      rw [lin_eq a z w hf] at hpa hpos
      rw [lin_eq b z w hf] at hpb hpos
      have h1 : t < quadratic a z / quadratic b z := by
        rw [lt_div_iff₀ hpb]; linarith
      exact lt_of_lt_of_le h1 (hmax z ⟨hpa, hpb⟩)
  · constructor
    · intro ht
      subst ht
      refine ⟨⟨zo, zw zo, feas_zw zo, ?_, ?_, ?_⟩, ?_⟩
      · rw [lin_eq a zo _ (feas_zw zo)]; exact hzo.1
      · rw [lin_eq b zo _ (feas_zw zo)]; exact hzo.2
      · rw [lin_eq a zo _ (feas_zw zo), lin_eq b zo _ (feas_zw zo), hqa]; ring
      · intro z w hf hpa hpb
        rw [lin_eq a z w hf] at hpa ⊢
        rw [lin_eq b z w hf] at hpb ⊢
        have := hmax z ⟨hpa, hpb⟩
        rw [div_le_iff₀ hpb] at this
        linarith
    · rintro ⟨⟨z, w, hf, hpa, hpb, heq⟩, hall⟩
      rw [lin_eq a z w hf] at hpa heq
      rw [lin_eq b z w hf] at hpb heq
      have h1 : t ≤ optimum := by
        have : t = quadratic a z / quadratic b z := by
          rw [eq_div_iff hpb.ne']; linarith
        rw [this]; exact hmax z ⟨hpa, hpb⟩
      have h2 : optimum ≤ t := by
        have := hall zo (zw zo) (feas_zw zo)
          (by rw [lin_eq a zo _ (feas_zw zo)]; exact hzo.1)
          (by rw [lin_eq b zo _ (feas_zw zo)]; exact hzo.2)
        rw [lin_eq a zo _ (feas_zw zo), lin_eq b zo _ (feas_zw zo), hqa] at this
        nlinarith [hzo.2]
      exact le_antisymm h1 h2
