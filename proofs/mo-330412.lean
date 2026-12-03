import OMAStatements.S_mo_330412

open Polynomial

theorem ZetaAux.no_sqrt (R : ℝ[X]) (h : R ^ 2 = X ^ 2 + 1) : False := by
  have hdeg : R.natDegree = 1 := by
    have h1 := congrArg natDegree h
    rw [natDegree_pow, show (X ^ 2 + 1 : ℝ[X]) = X ^ 2 + C 1 by simp, natDegree_X_pow_add_C] at h1
    omega
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, R = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hdeg.le⟩
  have e0 := congrArg (eval 0) h
  have e1 := congrArg (eval 1) h
  have e2 := congrArg (eval (-1)) h
  simp [hab] at e0 e1 e2
  have ha : a = 0 := by
    rcases e0 with rfl | rfl <;> nlinarith
  subst ha
  rcases e0 with rfl | rfl <;> norm_num at e1

theorem OMA.solution : type_of% @OMA.S_mo_330412.main := by
  intro n hodd hn2 
  rintro ⟨A, hA⟩
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  let i0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  let i1 : Fin (2 * m + 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : Fin (2 * m + 1) → ℝ := Pi.single i0 1
  let e1 : Fin (2 * m + 1) → ℝ := Pi.single i1 1
  let MP : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ[X] :=
    Matrix.of fun i j => C (A e1 i j) + X * C (A e0 i j)
  have hD : ∀ s : ℝ, eval s MP.det = Matrix.det (A (e1 + s • e0)) := by
    intro s
    have h1 : eval s MP.det = ((evalRingHom s).mapMatrix MP).det := RingHom.map_det (evalRingHom s) MP
    rw [h1]
    congr 1
    ext i j
    simp [MP, map_add, map_smul]
    ring
  have hsq : ∀ s : ℝ, ∑ i, ((e1 + s • e0) i) ^ 2 = s ^ 2 + 1 := by
    intro s
    rw [Finset.sum_eq_add i0 i1 hne]
    · simp [e0, e1, Pi.single_apply, hne, hne.symm]
    · intro c _ hc
      simp [e0, e1, Pi.single_apply, hc.1, hc.2]
    · simp
    · simp
  have hpoly : MP.det ^ 2 = (X ^ 2 + 1) ^ (2 * m + 1) := by
    apply Polynomial.funext
    intro s
    simp only [eval_pow, eval_add, eval_X, eval_one]
    rw [hD, hA, hsq]
  have hX : (X ^ 2 + 1 : ℝ[X]) ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp at this
  have hQ : ((X ^ 2 + 1 : ℝ[X]) ^ m) ≠ 0 := pow_ne_zero _ hX
  have hfac : MP.det ^ 2 = ((X ^ 2 + 1 : ℝ[X]) ^ m) ^ 2 * (X ^ 2 + 1) := by
    rw [hpoly]; ring
  have hdvd : ((X ^ 2 + 1 : ℝ[X]) ^ m) ∣ MP.det :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 2) two_ne_zero).mp ⟨_, hfac⟩
  obtain ⟨R, hR⟩ := hdvd
  have hR2 : R ^ 2 = X ^ 2 + 1 := by
    rw [hR, mul_pow] at hfac
    exact mul_left_cancel₀ (pow_ne_zero 2 hQ) hfac
  exact ZetaAux.no_sqrt R hR2
