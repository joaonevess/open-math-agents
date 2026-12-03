import OMAStatements.S_mo_138162

open Matrix
open scoped Matrix

namespace ZetaAux

theorem final : ∀ (n m : ℕ) (A₀ P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ), P.PosSemidef →
    (∃ x : Fin m → ℝ, A₀ + ∑ i, x i • A i = P) →
    ∃ (S : Finset (Fin m)) (x : Fin m → ℝ),
      let B : Matrix (Fin n × Fin n) S ℝ := fun p i => A i p.1 p.2
      IsUnit (Bᵀ * B).det ∧
      (∀ i : S, x i = (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (fun p => (P - A₀) p.1 p.2)) i) ∧
      (∀ i ∉ S, x i = 0) ∧ A₀ + ∑ i, x i • A i = P := by
  intro n m A₀ P A _ ⟨x₀, hx₀⟩
  classical
  set v : Fin m → (Fin n × Fin n → ℝ) := fun i p => A i p.1 p.2 with hv
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℝ) (v := v)
    (s := (∅ : Set (Fin m))) (t := Set.univ) (linearIndepOn_empty ℝ v) (Set.empty_subset _)
  set S : Finset (Fin m) := Finset.univ.filter (fun i => i ∈ b) with hS
  have hSb : (S : Set (Fin m)) = b := by ext i; simp [hS]
  rw [← hSb] at hspan hli
  have hli' : LinearIndependent ℝ (fun i : S => v i) := hli
  set D : Fin n × Fin n → ℝ := fun p => (P - A₀) p.1 p.2 with hD
  have hDsum : D = ∑ i, x₀ i • v i := by
    ext p
    have := congrFun (congrFun hx₀ p.1) p.2
    simp only [hD, hv, Matrix.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    linarith
  have hDmem : D ∈ Submodule.span ℝ (v '' (S : Set (Fin m))) := by
    rw [hDsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hspan ⟨i, Set.mem_univ _, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hDmem
  let B : Matrix (Fin n × Fin n) S ℝ := fun p i => A i p.1 p.2
  have hBc : B *ᵥ c = D := by
    ext p
    have := congrFun hc p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv] at this
    simp only [Matrix.mulVec, dotProduct, B]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinj : Function.Injective B.mulVec := by
    intro y z hyz
    have h0 : ∑ i : S, (y i - z i) • v i = 0 := by
      ext p
      have := congrFun hyz p
      simp only [Matrix.mulVec, dotProduct, B] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, hv]
      rw [sub_eq_zero]
      calc ∑ i : S, y i * A i p.1 p.2 = ∑ i : S, A i p.1 p.2 * y i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = ∑ i : S, A i p.1 p.2 * z i := this
        _ = _ := Finset.sum_congr rfl fun i _ => mul_comm _ _
    have := Fintype.linearIndependent_iff.1 hli' _ h0
    funext i
    exact sub_eq_zero.1 (this i)
  have hpd : (Bᴴ * B).PosDef := Matrix.PosDef.conjTranspose_mul_self B hinj
  have hBB : Bᴴ = Bᵀ := conjTranspose_eq_transpose_of_trivial B
  rw [hBB] at hpd
  have hU : IsUnit (Bᵀ * B) := hpd.isUnit
  have hdet : IsUnit (Bᵀ * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  let x : Fin m → ℝ := fun i => if h : i ∈ S then c ⟨i, h⟩ else 0
  refine ⟨S, x, hdet, ?_, ?_, ?_⟩
  · intro i
    have h1 : (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ D) = c := by
      rw [← hBc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec c Bᵀ B, Matrix.mulVec_mulVec]
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    show x i = (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ D) i
    rw [h1]
    simp [x]
  · intro i hi
    simp [x, hi]
  · ext p q
    have h2 := congrFun hBc (p, q)
    have h3 : ∑ i, x i * A i p q = ∑ i : S, c i * A i p q := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [x, hi]),
        ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [x]
    have h4 : (B *ᵥ c) (p, q) = ∑ i : S, c i * A i p q := by
      simp only [Matrix.mulVec, dotProduct, B]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h5 : D (p, q) = P p q - A₀ p q := rfl
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h3, ← h4, h2, h5]
    ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_138162.main := ZetaAux.final
