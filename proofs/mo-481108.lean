import OMAStatements.S_mo_481108


namespace ZA481108
open Finset

def Nmap (n : ℕ) (i : Fin (n+1)) :
    EuclideanSpace ℝ (Fin (n+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n+1-1)) where
  toFun x := WithLp.toLp 2 (fun j : Fin n => x (i.succAbove j))
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

def Phi (n : ℕ) (i : Fin (n+1)) (y : EuclideanSpace ℝ (Fin (n+1-1))) :
    EuclideanSpace ℝ (Fin (n+1)) :=
  WithLp.toLp 2 (Fin.insertNth i 0 (fun j : Fin n => y j))

lemma err (n : ℕ) (i : Fin (n+1)) (x : EuclideanSpace ℝ (Fin (n+1))) :
    ‖x - Phi n i (Nmap n i x)‖ = |x i| := by
  have : x - Phi n i (Nmap n i x) = WithLp.toLp 2 (Pi.single i (x i)) := by
    ext k
    rcases Fin.eq_self_or_eq_succAbove i k with h | ⟨j, rfl⟩
    · subst h; simp [Phi, Nmap]
    · simp [Phi, Nmap, Fin.succAbove_ne]
  rw [this, EuclideanSpace.norm_eq]
  simp [Pi.single_apply, Real.sqrt_sq_eq_abs]

lemma partA (n : ℕ) (N : EuclideanSpace ℝ (Fin (n+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n+1-1)))
    (φ : EuclideanSpace ℝ (Fin (n+1-1)) → EuclideanSpace ℝ (Fin (n+1))) :
    ∃ x : EuclideanSpace ℝ (Fin (n+1)), ‖x‖ ≤ 1 ∧ 1 ≤ ‖x - φ (N x)‖ := by
  have hker : LinearMap.ker N ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set u : EuclideanSpace ℝ (Fin (n+1)) := (‖v‖⁻¹) • v with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  have hNu : N u = 0 := by
    rw [hu, map_smul, LinearMap.mem_ker.mp hv, smul_zero]
  have h2 : ‖u - φ 0‖ + ‖-u - φ 0‖ ≥ 2 := by
    have : ‖u - (-u)‖ ≤ ‖u - φ 0‖ + ‖-u - φ 0‖ := by
      calc ‖u - (-u)‖ = ‖(u - φ 0) - (-u - φ 0)‖ := by congr 1; abel
        _ ≤ ‖u - φ 0‖ + ‖-u - φ 0‖ := norm_sub_le _ _
    have h3 : ‖u - (-u)‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hun]; norm_num
    linarith
  by_cases h : 1 ≤ ‖u - φ 0‖
  · refine ⟨u, hun.le, ?_⟩
    rw [hNu]; exact h
  · refine ⟨-u, by rw [norm_neg, hun], ?_⟩
    rw [map_neg, hNu, neg_zero]
    linarith

lemma partB (n : ℕ) (x : EuclideanSpace ℝ (Fin (n+1))) (hx : ‖x‖ ≤ 1) :
    (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n+1), ‖x - Phi n i (Nmap n i x)‖ ≤
      1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  simp only [err]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hpos.le
  have hcs : (∑ i : Fin (n+1), |x i|) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n+1), |x i| ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (n+1)))) (f := fun i => |x i|)
    simpa using this
  have hn2 : ∑ i : Fin (n+1), |x i| ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by
    have := norm_nonneg x
    nlinarith
  have hS : ∑ i : Fin (n+1), |x i| ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    apply le_of_sq_le_sq _ hs.le
    rw [hsq]
    calc (∑ i : Fin (n+1), |x i|) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n+1), |x i| ^ 2 := hcs
      _ ≤ ((n + 1 : ℕ) : ℝ) * 1 := by rw [hn2]; exact mul_le_mul_of_nonneg_left hx2 hpos.le
      _ = _ := mul_one _
  rw [one_div_mul_eq_div, div_le_div_iff₀ hpos hs]
  calc (∑ i : Fin (n+1), |x i|) * Real.sqrt ((n + 1 : ℕ) : ℝ)
      ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_right hS hs.le
    _ = ((n + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hpos.le
    _ = 1 * ((n + 1 : ℕ) : ℝ) := (one_mul _).symm

end ZA481108

open ZA481108 in
theorem OMA.solution : type_of% @OMA.S_mo_481108.main := by
  intro C hC
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C ^ 2 < (n + 1 : ℕ) ∧ 1 ≤ n := by
    refine ⟨⌈C ^ 2⌉₊ + 1, ?_, by omega⟩
    have := Nat.le_ceil (C ^ 2)
    push_cast
    linarith
  refine ⟨n + 1, by omega, ?_, fun N φ => partA n N φ, Nmap n, Phi n, fun x hx => ?_⟩
  · apply Real.lt_sqrt_of_sq_lt
    exact hn.1
  · exact partB n x hx
