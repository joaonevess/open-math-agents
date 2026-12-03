import OMAStatements.S_mo_248921

theorem ZetaAux.l1_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ OMA.S_mo_248921.l1 u :=
  Finset.sum_nonneg (fun i _ => abs_nonneg _)

theorem ZetaAux.l2_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ OMA.S_mo_248921.l2 u :=
  Real.sqrt_nonneg _

theorem ZetaAux.l1_add_le {n : ℕ} (u v : Fin n → ℝ) :
    OMA.S_mo_248921.l1 (u + v) ≤ OMA.S_mo_248921.l1 u + OMA.S_mo_248921.l1 v := by
  unfold OMA.S_mo_248921.l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by simpa using abs_add_le (u i) (v i))

theorem ZetaAux.l1_le {n : ℕ} (v : Fin n → ℝ) :
    OMA.S_mo_248921.l1 v ≤ Real.sqrt n * OMA.S_mo_248921.l2 v := by
  unfold OMA.S_mo_248921.l1 OMA.S_mo_248921.l2
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq_abs] at this
  simpa [nsmul_eq_mul] using this

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ hpos ht hopt x y η
  obtain ⟨huv, hmin⟩ := hopt
  have hx0 := ZetaAux.l1_nonneg u
  have hy0 := ZetaAux.l2_nonneg v
  have hw0 := hmin 0
  have hl2zero : OMA.S_mo_248921.l2 (0 : Fin n → ℝ) = 0 := by simp [OMA.S_mo_248921.l2]
  have ha : a = u + v := huv.symm
  have h1 : x + t * y ≤ OMA.S_mo_248921.l1 a := by
    have := hmin 0
    simpa [hl2zero] using this
  have h2 : OMA.S_mo_248921.l1 a ≤ x + Real.sqrt n * y := by
    calc OMA.S_mo_248921.l1 a = OMA.S_mo_248921.l1 (u + v) := by rw [← ha]
      _ ≤ x + OMA.S_mo_248921.l1 v := ZetaAux.l1_add_le u v
      _ ≤ x + Real.sqrt n * y := by
        have := ZetaAux.l1_le v
        show x + OMA.S_mo_248921.l1 v ≤ x + Real.sqrt n * y
        linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show 0 ≤ OMA.S_mo_248921.l1 a - (x + t * y)
    linarith
  · show OMA.S_mo_248921.l1 a - (x + t * y) ≤ (Real.sqrt n - t) * y
    nlinarith
  · intro δ hδ hδa
    show (Real.sqrt n - t) * (Real.sqrt n * δ) ≤ OMA.S_mo_248921.l1 a - (x + t * y)
    have hc := hmin (fun _ => δ)
    have e1 : OMA.S_mo_248921.l1 (a - fun _ : Fin n => δ) = OMA.S_mo_248921.l1 a - n * δ := by
      unfold OMA.S_mo_248921.l1
      have hA : ∑ i, |a i| = ∑ i, a i := Finset.sum_congr rfl (fun i _ => abs_of_pos (hpos i))
      rw [hA]
      calc ∑ i, |(a - fun _ : Fin n => δ) i| = ∑ i, (a i - δ) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [Pi.sub_apply]
            exact abs_of_nonneg (by linarith [hδa i])
        _ = ∑ i, a i - n * δ := by
            rw [Finset.sum_sub_distrib]
            simp
    have e2 : OMA.S_mo_248921.l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
      unfold OMA.S_mo_248921.l2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    rw [e1, e2] at hc
    have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    show (Real.sqrt n - t) * (Real.sqrt n * δ) ≤ OMA.S_mo_248921.l1 a - (x + t * y)
    nlinarith
  · intro hlt
    have hy : y ≤ 0 := by
      have : (t - Real.sqrt n) * y ≤ 0 := by nlinarith
      by_contra hcon
      have hcon := not_le.mp hcon
      nlinarith
    have hy' : y = 0 := le_antisymm hy hy0
    have hv0 : v = 0 := by
      have : ∑ i, (v i)^2 = 0 := by
        have : Real.sqrt (∑ i, (v i)^2) = 0 := hy'
        exact (Real.sqrt_eq_zero (Finset.sum_nonneg (fun i _ => sq_nonneg _))).mp this
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp this i (Finset.mem_univ _)
      simpa using this
    refine ⟨?_, hy'⟩
    show OMA.S_mo_248921.l1 u = OMA.S_mo_248921.l1 a
    rw [← huv, hv0, add_zero]
