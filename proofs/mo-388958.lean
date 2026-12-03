import OMAStatements.S_mo_388958

open OMA.S_mo_388958

namespace ZetaAux

lemma core (h e f : Matrix (Fin 3) (Fin 3) ℂ)
    (he : h * e - e * h = 2 • e) (hf : h * f - f * h = -(2 • f)) (hh : e * f - f * e = h)
    (hc : ∀ Y, h * Y = Y * h ↔ Y ∈ levi) : False := by
  have hlev : ∀ Y ∈ levi, h * Y = Y * h := fun Y hY => (hc Y).mpr hY
  have E00 := hlev !![1,0,0;0,0,0;0,0,0] (by simp [levi])
  have E11 := hlev !![0,0,0;0,1,0;0,0,0] (by simp [levi])
  have E01 := hlev !![0,1,0;0,0,0;0,0,0] (by simp [levi])
  have d01 : h 0 1 = 0 := by
    have := congrFun (congrFun E00 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    first | exact this | exact this.symm
  have d02 : h 0 2 = 0 := by
    have := congrFun (congrFun E00 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    first | exact this | exact this.symm
  have d10 : h 1 0 = 0 := by
    have := congrFun (congrFun E00 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    first | exact this | exact this.symm
  have d20 : h 2 0 = 0 := by
    have := congrFun (congrFun E00 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    first | exact this | exact this.symm
  have d12 : h 1 2 = 0 := by
    have := congrFun (congrFun E11 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    first | exact this | exact this.symm
  have d21 : h 2 1 = 0 := by
    have := congrFun (congrFun E11 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    first | exact this | exact this.symm
  have h11 : h 1 1 = h 0 0 := by
    have := congrFun (congrFun E01 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, d01, d02, d10, d12, d20, d21] at this
    first | exact this | exact this.symm
  have hne : h 2 2 ≠ h 0 0 := by
    intro hab
    have hcomm : h * !![0,0,1;0,0,0;0,0,0] = !![0,0,1;0,0,0;0,0,0] * h := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, d01, d02, d10, d12, d20, d21, h11, hab]
    have := (hc _).mp hcomm
    simp [levi] at this
  have hd : ∀ i j, i ≠ j → h i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact d01 | exact d02 | exact d10 | exact d12 | exact d20 | exact d21
  have hmul : ∀ (X : Matrix (Fin 3) (Fin 3) ℂ) i j, (h * X) i j = h i i * X i j := by
    intro X i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rw [hd i k (Ne.symm hk), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hmul' : ∀ (X : Matrix (Fin 3) (Fin 3) ℂ) i j, (X * h) i j = X i j * h j j := by
    intro X i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk
      rw [hd k j hk, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have eE : ∀ i j, (h i i - h j j - 2) * e i j = 0 := by
    intro i j
    have := congrFun (congrFun he i) j
    rw [Matrix.sub_apply, hmul, hmul'] at this
    rw [Matrix.smul_apply] at this
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at this
    linear_combination this
  have fE : ∀ i j, (h i i - h j j + 2) * f i j = 0 := by
    intro i j
    have := congrFun (congrFun hf i) j
    rw [Matrix.sub_apply, hmul, hmul', Matrix.neg_apply, Matrix.smul_apply] at this
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at this
    linear_combination this
  have hdiag : ∀ i, h i i = if i = 2 then h 2 2 else h 0 0 := by
    intro i
    fin_cases i <;> simp [h11]
  -- block entries vanish
  have z : ∀ i j : Fin 3, (i = 2 ↔ j = 2) → e i j = 0 ∧ f i j = 0 := by
    intro i j hij
    have hl : h i i - h j j = 0 := by
      rw [hdiag i, hdiag j]
      by_cases hi : i = 2
      · have hj : j = 2 := hij.mp hi
        simp [hi, hj]
      · have hj : ¬ j = 2 := fun hj => hi (hij.mpr hj)
        simp [hi, hj]
    refine ⟨?_, ?_⟩
    · have := eE i j
      rw [hl] at this
      have h2 : ((0:ℂ) - 2) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp this).resolve_left h2
    · have := fE i j
      rw [hl] at this
      have h2 : ((0:ℂ) + 2) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp this).resolve_left h2
  obtain ⟨e00, f00⟩ := z 0 0 (by decide)
  obtain ⟨e01, f01⟩ := z 0 1 (by decide)
  obtain ⟨e10, f10⟩ := z 1 0 (by decide)
  obtain ⟨e11, f11⟩ := z 1 1 (by decide)
  obtain ⟨e22, f22⟩ := z 2 2 (by decide)
  have ne02 : h 0 0 - h 2 2 - 2 ≠ 0 → e 0 2 = 0 := fun hn =>
    (mul_eq_zero.mp (eE 0 2)).resolve_left hn
  have ne12 : h 0 0 - h 2 2 - 2 ≠ 0 → e 1 2 = 0 := fun hn => by
    have := eE 1 2
    rw [h11] at this
    exact (mul_eq_zero.mp this).resolve_left hn
  have ne20 : h 2 2 - h 0 0 - 2 ≠ 0 → e 2 0 = 0 := fun hn =>
    (mul_eq_zero.mp (eE 2 0)).resolve_left hn
  have ne21 : h 2 2 - h 0 0 - 2 ≠ 0 → e 2 1 = 0 := fun hn => by
    have := eE 2 1
    rw [h11] at this
    exact (mul_eq_zero.mp this).resolve_left hn
  have nf02 : h 0 0 - h 2 2 + 2 ≠ 0 → f 0 2 = 0 := fun hn =>
    (mul_eq_zero.mp (fE 0 2)).resolve_left hn
  have nf12 : h 0 0 - h 2 2 + 2 ≠ 0 → f 1 2 = 0 := fun hn => by
    have := fE 1 2
    rw [h11] at this
    exact (mul_eq_zero.mp this).resolve_left hn
  have nf20 : h 2 2 - h 0 0 + 2 ≠ 0 → f 2 0 = 0 := fun hn =>
    (mul_eq_zero.mp (fE 2 0)).resolve_left hn
  have nf21 : h 2 2 - h 0 0 + 2 ≠ 0 → f 2 1 = 0 := fun hn => by
    have := fE 2 1
    rw [h11] at this
    exact (mul_eq_zero.mp this).resolve_left hn
  by_cases c1 : h 0 0 - h 2 2 = 2
  · have e20 := ne20 (fun hh2 => by
      apply (show (4:ℂ) ≠ 0 by norm_num)
      linear_combination -c1 - hh2)
    have e21 := ne21 (fun hh2 => by
      apply (show (4:ℂ) ≠ 0 by norm_num)
      linear_combination -c1 - hh2)
    have f02 := nf02 (fun hh2 => by
      apply (show (4:ℂ) ≠ 0 by norm_num)
      linear_combination hh2 - c1)
    have f12 := nf12 (fun hh2 => by
      apply (show (4:ℂ) ≠ 0 by norm_num)
      linear_combination hh2 - c1)
    have q00 : e 0 2 * f 2 0 = h 0 0 := by
      have := congrFun (congrFun hh 0) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e20, e21, f02, f12] at this
      first | linear_combination this | linear_combination -this
    have q11 : e 1 2 * f 2 1 = h 1 1 := by
      have := congrFun (congrFun hh 1) 1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e20, e21, f02, f12] at this
      first | linear_combination this | linear_combination -this
    have q01 : e 0 2 * f 2 1 = 0 := by
      have := congrFun (congrFun hh 0) 1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e20, e21, f02, f12] at this
      first | linear_combination this | linear_combination -this
    have q10 : e 1 2 * f 2 0 = 0 := by
      have := congrFun (congrFun hh 1) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e20, e21, f02, f12] at this
      first | linear_combination this | linear_combination -this
    have q22 : h 2 2 = - (f 2 0 * e 0 2 + f 2 1 * e 1 2) := by
      have := congrFun (congrFun hh 2) 2
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e20, e21, f02, f12] at this
      first | linear_combination this | linear_combination -this
    have hA : h 0 0 * h 0 0 = 0 := by
      have h1 : h 0 0 * h 0 0 = (e 0 2 * f 2 0) * (e 1 2 * f 2 1) := by rw [q00, q11, h11]
      rw [h1]
      calc (e 0 2 * f 2 0) * (e 1 2 * f 2 1) = (e 0 2 * f 2 1) * (e 1 2 * f 2 0) := by ring
        _ = 0 := by rw [q01, q10]; ring
    have h00 : h 0 0 = 0 := mul_self_eq_zero.mp hA
    apply hne
    linear_combination q22 - q00 - q11 - 3 * h00 - h11
  by_cases c2 : h 0 0 - h 2 2 = -2
  · have e02 := ne02 (fun hh2 => by
      apply (show (4:ℂ) ≠ 0 by norm_num)
      linear_combination c2 - hh2)
    have e12 := ne12 (fun hh2 => by
      apply (show (4:ℂ) ≠ 0 by norm_num)
      linear_combination c2 - hh2)
    have f20 := nf20 (fun hh2 => by
      apply (show (4:ℂ) ≠ 0 by norm_num)
      linear_combination hh2 + c2)
    have f21 := nf21 (fun hh2 => by
      apply (show (4:ℂ) ≠ 0 by norm_num)
      linear_combination hh2 + c2)
    have q00 : f 0 2 * e 2 0 = - h 0 0 := by
      have := congrFun (congrFun hh 0) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e02, e12, f20, f21] at this
      first | linear_combination this | linear_combination -this
    have q11 : f 1 2 * e 2 1 = - h 1 1 := by
      have := congrFun (congrFun hh 1) 1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e02, e12, f20, f21] at this
      first | linear_combination this | linear_combination -this
    have q01 : f 0 2 * e 2 1 = 0 := by
      have := congrFun (congrFun hh 0) 1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e02, e12, f20, f21] at this
      first | linear_combination this | linear_combination -this
    have q10 : f 1 2 * e 2 0 = 0 := by
      have := congrFun (congrFun hh 1) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e02, e12, f20, f21] at this
      first | linear_combination this | linear_combination -this
    have q22 : h 2 2 = e 2 0 * f 0 2 + e 2 1 * f 1 2 := by
      have := congrFun (congrFun hh 2) 2
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e02, e12, f20, f21] at this
      first | linear_combination this | linear_combination -this
    have hA : h 0 0 * h 0 0 = 0 := by
      have h1 : h 0 0 * h 0 0 = (f 0 2 * e 2 0) * (f 1 2 * e 2 1) := by
        rw [q00, q11, h11]; ring
      rw [h1]
      calc (f 0 2 * e 2 0) * (f 1 2 * e 2 1) = (f 0 2 * e 2 1) * (f 1 2 * e 2 0) := by ring
        _ = 0 := by rw [q01, q10]; ring
    have h00 : h 0 0 = 0 := mul_self_eq_zero.mp hA
    apply hne
    linear_combination q22 + q00 + q11 - 3 * h00 - h11
  · have e02 := ne02 (fun hh2 => c1 (by linear_combination hh2))
    have e12 := ne12 (fun hh2 => c1 (by linear_combination hh2))
    have e20 := ne20 (fun hh2 => c2 (by linear_combination -hh2))
    have e21 := ne21 (fun hh2 => c2 (by linear_combination -hh2))
    have f02 := nf02 (fun hh2 => c2 (by linear_combination hh2))
    have f12 := nf12 (fun hh2 => c2 (by linear_combination hh2))
    have f20 := nf20 (fun hh2 => c1 (by linear_combination -hh2))
    have f21 := nf21 (fun hh2 => c1 (by linear_combination -hh2))
    have q00 : h 0 0 = 0 := by
      have := congrFun (congrFun hh 0) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e02, e12, e20, e21, f02, f12, f20, f21] at this
      first | linear_combination this | linear_combination -this
    have q22 : h 2 2 = 0 := by
      have := congrFun (congrFun hh 2) 2
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, e00, e01, e10, e11, e22, f00, f01, f10, f11, f22, d01, d10, e02, e12, e20, e21, f02, f12, f20, f21] at this
      first | linear_combination this | linear_combination -this
    exact hne (by rw [q22, q00])

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_388958.main := by
  rintro ⟨e, h, f, P, he, hf, hh, hset⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : Matrix (Fin 3) (Fin 3) ℂ, Pm = (P : Matrix (Fin 3) (Fin 3) ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨Qm, hQm⟩ : ∃ Qm : Matrix (Fin 3) (Fin 3) ℂ,
      Qm = ((P⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) := ⟨_, rfl⟩
  rw [← hPm, ← hQm] at hset
  have hPQ : Pm * Qm = 1 := by rw [hPm, hQm]; exact Units.mul_inv P
  have hQP : Qm * Pm = 1 := by rw [hPm, hQm]; exact Units.inv_mul P
  have hconj : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
      (Qm * X * Pm) * (Qm * Y * Pm) = Qm * (X * Y) * Pm := by
    intro X Y
    calc (Qm * X * Pm) * (Qm * Y * Pm) = Qm * X * (Pm * Qm) * Y * Pm := by simp only [mul_assoc]
      _ = Qm * (X * Y) * Pm := by rw [hPQ]; simp only [mul_assoc, mul_one]
  apply ZetaAux.core (Qm * h * Pm) (Qm * e * Pm) (Qm * f * Pm)
  · have : (Qm * h * Pm) * (Qm * e * Pm) - (Qm * e * Pm) * (Qm * h * Pm) =
        Qm * (h * e - e * h) * Pm := by
      rw [hconj, hconj, mul_sub, sub_mul]
    rw [this, he, mul_smul_comm, smul_mul_assoc]
  · have : (Qm * h * Pm) * (Qm * f * Pm) - (Qm * f * Pm) * (Qm * h * Pm) =
        Qm * (h * f - f * h) * Pm := by
      rw [hconj, hconj, mul_sub, sub_mul]
    rw [this, hf, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  · have : (Qm * e * Pm) * (Qm * f * Pm) - (Qm * f * Pm) * (Qm * e * Pm) =
        Qm * (e * f - f * e) * Pm := by
      rw [hconj, hconj, mul_sub, sub_mul]
    rw [this, hh]
  · intro Y
    constructor
    · intro hY
      have hmem : Pm * Y * Qm ∈ {X : Matrix (Fin 3) (Fin 3) ℂ | h * X - X * h = 0} := by
        show h * (Pm * Y * Qm) - (Pm * Y * Qm) * h = 0
        have : h * (Pm * Y * Qm) - (Pm * Y * Qm) * h =
            Pm * ((Qm * h * Pm) * Y - Y * (Qm * h * Pm)) * Qm := by
          calc h * (Pm * Y * Qm) - (Pm * Y * Qm) * h
              = (Pm * Qm) * h * Pm * Y * Qm - Pm * Y * Qm * h * (Pm * Qm) := by
                rw [hPQ]; simp only [one_mul, mul_one, mul_assoc]
            _ = Pm * ((Qm * h * Pm) * Y - Y * (Qm * h * Pm)) * Qm := by
                simp only [mul_sub, sub_mul, mul_assoc]
        rw [this, hY, sub_self, mul_zero, zero_mul]
      rw [hset] at hmem
      obtain ⟨Y', hY', hXY⟩ := hmem
      have hYY : Y = Y' := by
        calc Y = (Qm * Pm) * Y * (Qm * Pm) := by rw [hQP]; simp
          _ = Qm * (Pm * Y * Qm) * Pm := by simp only [mul_assoc]
          _ = Qm * (Pm * Y' * Qm) * Pm := by rw [hXY]
          _ = (Qm * Pm) * Y' * (Qm * Pm) := by simp only [mul_assoc]
          _ = Y' := by rw [hQP]; simp
      rw [hYY]; exact hY'
    · intro hY
      have hmem : Pm * Y * Qm ∈ {X : Matrix (Fin 3) (Fin 3) ℂ |
          ∃ Y ∈ levi, X = Pm * Y * Qm} := ⟨Y, hY, rfl⟩
      rw [← hset] at hmem
      have h0 : h * (Pm * Y * Qm) - (Pm * Y * Qm) * h = 0 := hmem
      have h1 : (Qm * h * Pm) * Y - Y * (Qm * h * Pm) =
          Qm * (h * (Pm * Y * Qm) - (Pm * Y * Qm) * h) * Pm := by
        calc (Qm * h * Pm) * Y - Y * (Qm * h * Pm)
            = Qm * h * Pm * Y * (Qm * Pm) - (Qm * Pm) * Y * Qm * h * Pm := by
              rw [hQP]; simp only [mul_one, one_mul, mul_assoc]
          _ = Qm * (h * (Pm * Y * Qm) - (Pm * Y * Qm) * h) * Pm := by
              simp only [mul_sub, sub_mul, mul_assoc]
      rw [h0, mul_zero, zero_mul] at h1
      exact sub_eq_zero.mp h1
