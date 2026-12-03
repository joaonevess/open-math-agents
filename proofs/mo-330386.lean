import OMAStatements.S_mo_330386

namespace ZetaAux

open Matrix

lemma exists_right_inv {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℤ)
    (hsurj : Function.Surjective (fun v : Fin n → ℚ => (A.map fun x => (x : ℚ)) *ᵥ v)) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ z : Fin 3 → Fin n → ℤ,
      ∀ i, A *ᵥ z i = N • (Pi.single i 1 : Fin 3 → ℤ) := by
  choose w hw using fun i : Fin 3 => hsurj (Pi.single i 1)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (Fin 3 × Fin n)) (fun p => w p.1 p.2)
  choose z hz using fun p : Fin 3 × Fin n => hb p (Finset.mem_univ _)
  refine ⟨(b : ℤ), nonZeroDivisors.coe_ne_zero b, fun i k => z (i, k), ?_⟩
  intro i
  funext j
  have h1 := congrFun (hw i) j
  simp only [mulVec, dotProduct, Matrix.map_apply] at h1
  have h2 : ((∑ k, A j k * z (i, k) : ℤ) : ℚ) = (((b : ℤ) • (Pi.single i 1 : Fin 3 → ℤ) j : ℤ) : ℚ) := by
    push_cast
    have h3 : ∀ k, ((z (i, k) : ℤ) : ℚ) = (b : ℤ) * w i k := by
      intro k
      have := hz (i, k)
      simpa [Algebra.smul_def] using this
    simp only [h3]
    have h4 : (∑ k, (A j k : ℚ) * ((b : ℤ) * w i k)) = (b : ℤ) * ∑ k, (A j k : ℚ) * w i k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4, h1]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_apply, hij]
  have h5 : (∑ k, A j k * z (i, k) : ℤ) = ((b : ℤ) • (Pi.single i 1 : Fin 3 → ℤ) j : ℤ) := by
    exact_mod_cast h2
  simpa [mulVec, dotProduct] using h5

lemma sum_char_zero (q : ℕ) [NeZero q] (n : ℕ) (c : Fin n → ZMod q) (hc : c ≠ 0) :
    ∑ h : Fin n → ZMod q, ZMod.stdAddChar (c ⬝ᵥ h) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hc (funext hcon)
  let φ : AddChar (Fin n → ZMod q) ℂ :=
    (ZMod.stdAddChar (N := q)).compAddMonoidHom (AddMonoidHom.mk' (fun h => c ⬝ᵥ h) (dotProduct_add c))
  have hφ : φ ≠ 1 := by
    intro h1
    have h2 := ZMod.isPrimitive_stdAddChar q hj
    apply h2
    ext x
    have h3 := DFunLike.congr_fun h1 (Pi.single j x)
    simpa [φ, AddChar.mulShift_apply] using h3
  have := AddChar.sum_eq_zero_of_ne_one hφ
  simpa [φ] using this

end ZetaAux

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_330386.main := by
  classical
  intro n A hsurj
  obtain ⟨N, hN, z, hz⟩ := ZetaAux.exists_right_inv A hsurj
  refine ⟨N.natAbs, ?_⟩
  intro q _ hq
  unfold OMA.S_mo_330386.completeSum
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨b, hb⟩ := (Finset.mem_filter.1 ha).2
  have hne : Matrix.vecMul a (A.map fun x => (x : ZMod q)) ≠ 0 := by
    intro h0
    have h1 : ∀ i, (N : ZMod q) * a i = 0 := by
      intro i
      have e1 := congrArg (fun v : Fin 3 → ℤ => (v i : ZMod q)) (hz i)
      have e2 : (N : ZMod q) * a i = a ⬝ᵥ ((A.map fun x => (x : ZMod q)) *ᵥ (fun k => (z i k : ZMod q))) := by
        have : ((A.map fun x => (x : ZMod q)) *ᵥ (fun k => (z i k : ZMod q))) = fun j => ((N • (Pi.single i 1 : Fin 3 → ℤ)) j : ZMod q) := by
          funext j
          have := congrFun (hz i) j
          have h' := congrArg (fun x : ℤ => (x : ZMod q)) this
          simpa [mulVec, dotProduct] using h'
        rw [this]
        simp [dotProduct, Pi.single_apply, mul_comm]
      have e3 : a ⬝ᵥ ((A.map fun x => (x : ZMod q)) *ᵥ (fun k => (z i k : ZMod q))) = 0 := by
        rw [Matrix.dotProduct_mulVec, h0]; simp
      rw [e2, e3]
    have h2 : (N : ZMod q) = 0 := by
      calc (N : ZMod q) = N * (a ⬝ᵥ b) := by rw [hb, mul_one]
        _ = ∑ i, (N : ZMod q) * a i * b i := by
          simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [h1 i]; simp
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd N q).1 h2
    have h4 : q ∣ N.natAbs := by
      exact Int.natCast_dvd.1 h3
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hN) h4
    omega
  have := ZetaAux.sum_char_zero q n _ hne
  simpa [Matrix.dotProduct_mulVec] using this
