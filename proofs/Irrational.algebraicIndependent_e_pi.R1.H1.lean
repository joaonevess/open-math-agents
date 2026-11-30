import OMAReductions.R_Irrational_algebraicIndependent_e_pi_R1

open Finset

namespace A9EPi

lemma rat_version
    (H : ∀ (d : ℕ) (c : Fin (d + 1) → Fin (d + 1) → ℤ),
      (∃ j : Fin (d + 1), c 0 j ≠ 0) →
      (∃ i : Fin (d + 1), c i 0 ≠ 0) →
      (∃ i j : Fin (d + 1), 0 < (i : ℕ) + (j : ℕ) ∧ c i j ≠ 0) →
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) ≠ 0)
    (d : ℕ) (r : Fin (d + 1) → Fin (d + 1) → ℚ)
    (h1 : ∃ j : Fin (d + 1), r 0 j ≠ 0)
    (h2 : ∃ i : Fin (d + 1), r i 0 ≠ 0)
    (h3 : ∃ i j : Fin (d + 1), 0 < (i : ℕ) + (j : ℕ) ∧ r i j ≠ 0) :
    (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (r i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) ≠ 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∏ i : Fin (d + 1), ∏ j : Fin (d + 1), (r i j).den := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    exact (r i j).den_pos
  have hdvd : ∀ i j, (r i j).den ∣ D := by
    intro i j
    rw [hD]
    exact (Finset.dvd_prod_of_mem (fun j => (r i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j : Fin (d + 1), (r i j).den) (Finset.mem_univ i))
  let c : Fin (d + 1) → Fin (d + 1) → ℤ := fun i j => (r i j).num * ((D / (r i j).den : ℕ) : ℤ)
  have hc : ∀ i j, (c i j : ℚ) = (D : ℚ) * r i j := by
    intro i j
    have hden : ((r i j).den : ℚ) ≠ 0 := by exact_mod_cast (r i j).den_pos.ne'
    simp only [c, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div (hdvd i j) hden]
    conv_rhs => rw [← Rat.num_div_den (r i j)]
    field_simp
    try ring
  have hcR : ∀ i j, (c i j : ℝ) = (D : ℝ) * (r i j : ℝ) := by
    intro i j
    have := congrArg (fun q : ℚ => (q : ℝ)) (hc i j)
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    exact this
  have hc0 : ∀ i j, r i j ≠ 0 → c i j ≠ 0 := by
    intro i j hr hcz
    have := hc i j
    rw [hcz, Int.cast_zero] at this
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    exact mul_ne_zero hDq hr this.symm
  intro hsum
  apply H d c
  · obtain ⟨j, hj⟩ := h1
    exact ⟨j, hc0 0 j hj⟩
  · obtain ⟨i, hi⟩ := h2
    exact ⟨i, hc0 i 0 hi⟩
  · obtain ⟨i, j, hij, hr⟩ := h3
    exact ⟨i, j, hij, hc0 i j hr⟩
  · simp_rw [hcR, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (r i j : ℝ) * (Real.exp (i : ℝ) * Real.pi ^ (j : ℕ))) = 0 by
      rw [← hsum]
      simp only [mul_assoc]]
    simp

lemma mono_apply0 (u v : ℕ) : (Finsupp.single (0 : Fin 2) u + Finsupp.single 1 v : Fin 2 →₀ ℕ) 0 = u := by
  simp

lemma mono_apply1 (u v : ℕ) : (Finsupp.single (0 : Fin 2) u + Finsupp.single 1 v : Fin 2 →₀ ℕ) 1 = v := by
  simp

lemma mono_eq (m : Fin 2 →₀ ℕ) : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) = m := by
  ext k
  fin_cases k <;> simp

theorem bridge
    (H : ∀ (d : ℕ) (c : Fin (d + 1) → Fin (d + 1) → ℤ),
      (∃ j : Fin (d + 1), c 0 j ≠ 0) →
      (∃ i : Fin (d + 1), c i 0 ≠ 0) →
      (∃ i j : Fin (d + 1), 0 < (i : ℕ) + (j : ℕ) ∧ c i j ≠ 0) →
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) ≠ 0) :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := by
  rw [algebraicIndependent_iff]
  intro (p : MvPolynomial (Fin 2) ℚ) hp
  by_contra hne
  have hsupp : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hne
  obtain ⟨a, ha_def⟩ : ∃ a, a = p.support.inf' hsupp (fun m => m 0) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = p.support.inf' hsupp (fun m => m 1) := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = p.totalDegree := ⟨_, rfl⟩
  let mono : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun u v => Finsupp.single 0 u + Finsupp.single 1 v
  let r : Fin (d + 1) → Fin (d + 1) → ℚ := fun i j => p.coeff (mono ((i : ℕ) + a) ((j : ℕ) + b))
  have ha : ∀ m ∈ p.support, a ≤ m 0 := fun m hm => by
    rw [ha_def]; exact Finset.inf'_le _ hm
  have hb : ∀ m ∈ p.support, b ≤ m 1 := fun m hm => by
    rw [hb_def]; exact Finset.inf'_le _ hm
  have hdeg : ∀ m ∈ p.support, m 0 + m 1 ≤ d := by
    intro m hm
    have := MvPolynomial.le_totalDegree hm
    rw [hd_def]
    convert this using 1
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  set e : ℝ := Real.exp 1 with he
  set F : (Fin 2 →₀ ℕ) → ℝ := fun m => ((p.coeff m : ℚ) : ℝ) * e ^ (m 0) * Real.pi ^ (m 1) with hF
  have heval : MvPolynomial.aeval ![e, Real.pi] p = ∑ m ∈ p.support, F m := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Finset.sum_congr rfl
    intro m _
    simp [hF, Fin.prod_univ_two, mul_assoc]
  have hinj : Set.InjOn (fun ij : Fin (d + 1) × Fin (d + 1) => mono ((ij.1 : ℕ) + a) ((ij.2 : ℕ) + b))
      (univ : Finset (Fin (d + 1) × Fin (d + 1))) := by
    intro x _ y _ hxy
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) hxy
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) hxy
    simp only [mono, mono_apply0, mono_apply1] at h0 h1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hsub : p.support ⊆ (univ : Finset (Fin (d + 1) × Fin (d + 1))).image
      (fun ij => mono ((ij.1 : ℕ) + a) ((ij.2 : ℕ) + b)) := by
    intro m hm
    rw [Finset.mem_image]
    refine ⟨(⟨m 0 - a, by have := hdeg m hm; omega⟩, ⟨m 1 - b, by have := hdeg m hm; omega⟩),
      Finset.mem_univ _, ?_⟩
    simp only [mono]
    rw [Nat.sub_add_cancel (ha m hm), Nat.sub_add_cancel (hb m hm)]
    exact mono_eq m
  have hzero : ∀ m ∈ (univ : Finset (Fin (d + 1) × Fin (d + 1))).image
      (fun ij => mono ((ij.1 : ℕ) + a) ((ij.2 : ℕ) + b)), m ∉ p.support → F m = 0 := by
    intro m _ hm
    have : p.coeff m = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hm
    simp [hF, this]
  have hsum_eq : ∑ m ∈ p.support, F m =
      e ^ a * Real.pi ^ b * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (r i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ) := by
    rw [Finset.sum_subset hsub hzero, Finset.sum_image hinj, Finset.mul_sum]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hF, mono, mono_apply0, mono_apply1, r, he]
    rw [← Real.exp_one_pow]
    ring
  have hzero_sum : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (r i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ) = 0 := by
    have hpos : e ^ a * Real.pi ^ b ≠ 0 := by
      have : 0 < e := Real.exp_pos 1
      have : 0 < Real.pi := Real.pi_pos
      positivity
    have := hp
    rw [heval, hsum_eq] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpos
    · exact h
  -- the three side conditions
  obtain ⟨m0, hm0, hm0a⟩ := Finset.exists_mem_eq_inf' hsupp (fun m => m 0)
  obtain ⟨m1, hm1, hm1b⟩ := Finset.exists_mem_eq_inf' hsupp (fun m => m 1)
  have c1 : ∃ j : Fin (d + 1), r 0 j ≠ 0 := by
    refine ⟨⟨m0 1 - b, by have := hdeg m0 hm0; omega⟩, ?_⟩
    simp only [r, mono, Fin.val_zero, zero_add]
    rw [Nat.sub_add_cancel (hb m0 hm0), ha_def, hm0a, mono_eq m0]
    exact (MvPolynomial.mem_support_iff.mp hm0)
  have c2 : ∃ i : Fin (d + 1), r i 0 ≠ 0 := by
    refine ⟨⟨m1 0 - a, by have := hdeg m1 hm1; omega⟩, ?_⟩
    simp only [r, mono, Fin.val_zero, zero_add]
    rw [Nat.sub_add_cancel (ha m1 hm1), hb_def, hm1b, mono_eq m1]
    exact (MvPolynomial.mem_support_iff.mp hm1)
  have c3 : ∃ i j : Fin (d + 1), 0 < (i : ℕ) + (j : ℕ) ∧ r i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := c1
    have hj0 : j = 0 := by
      by_contra hjne
      have : 0 < ((0 : Fin (d + 1)) : ℕ) + (j : ℕ) := by
        rw [Fin.val_zero, zero_add]
        exact Nat.pos_of_ne_zero (fun h => hjne (Fin.ext h))
      exact hj (hcon 0 j this)
    subst hj0
    have hcollapse : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (r i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ) = (r 0 0 : ℝ) := by
      rw [Fintype.sum_eq_single 0, Fintype.sum_eq_single 0]
      · simp
      · intro j hj
        have : 0 < ((0 : Fin (d + 1)) : ℕ) + (j : ℕ) := by
          rw [Fin.val_zero, zero_add]
          exact Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        simp [hcon 0 j this]
      · intro i hi
        apply Finset.sum_eq_zero
        intro j _
        have : 0 < (i : ℕ) + (j : ℕ) := by
          have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
          omega
        simp [hcon i j this]
    rw [hcollapse] at hzero_sum
    exact hj (by exact_mod_cast hzero_sum)
  exact rat_version H d r c1 c2 c3 hzero_sum

end A9EPi

theorem OMA.solution : OMA.R_Irrational_algebraicIndependent_e_pi_R1.H1 :=
  fun H => A9EPi.bridge H
