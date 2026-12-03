import OMAStatements.S_mo_336778

open Matrix

theorem ZetaAux.weighted_form {V : Type} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (hW : W.IsSymm) (v : V → ℝ) :
    (v ⬝ᵥ (diagonal (fun i => ∑ j, W i j) - W) *ᵥ v) =
      (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) / 2 := by
  have hL : ∀ i, (((diagonal fun i => ∑ j, W i j) - W) *ᵥ v) i = ∑ j, W i j * (v i - v j) := by
    intro i
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal]
    simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hs : ∑ i : V, ∑ j : V, W i j * (v i * (v i - v j)) =
      ∑ i : V, ∑ j : V, W i j * (v j * (v j - v i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hW.apply i j]
  have hsum : ∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2 =
      ∑ i : V, ∑ j : V, W i j * (v i * (v i - v j)) +
        ∑ i : V, ∑ j : V, W i j * (v j * (v j - v i)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlhs : (v ⬝ᵥ (diagonal (fun i => ∑ j, W i j) - W) *ᵥ v) =
      ∑ i : V, ∑ j : V, W i j * (v i * (v i - v j)) := by
    simp only [dotProduct, hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hlhs, hsum, ← hs]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_336778.main := by
  intro V _ _ G _ L energy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card,
      SimpleGraph.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  · intro v
    exact SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable G
  · intro v e h
    have h1 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G v
    rw [Matrix.toLinearMap₂'_apply'] at h1
    show (∑ i : V, ∑ j : V, if G.Adj i j then (v i - v j) ^ 2 else 0) / 2 = _
    rw [← h1]
    change v ⬝ᵥ (G.lapMatrix ℝ) *ᵥ v = _
    rw [show (G.lapMatrix ℝ) *ᵥ v = L *ᵥ v from rfl, h, dotProduct_smul, smul_eq_mul]
  · intro A v e
    rw [sub_mulVec, one_mulVec, sub_smul, one_smul]
    exact sub_right_inj.symm
  · intro W hW hnn Lw v
    refine ⟨ZetaAux.weighted_form W hW v, ?_⟩
    constructor
    · intro h i j hij
      have h0 : (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) = 0 := by
        have := ZetaAux.weighted_form W hW v
        change v ⬝ᵥ Lw *ᵥ v = _ at this
        rw [h, dotProduct_zero] at this
        linarith
      have hr : ∀ i ∈ Finset.univ, 0 ≤ ∑ j : V, W i j * (v i - v j) ^ 2 := fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _)
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hr).1 h0 i (Finset.mem_univ i)
      have hc : ∀ j ∈ Finset.univ, 0 ≤ W i j * (v i - v j) ^ 2 := fun j _ =>
        mul_nonneg (hnn i j) (sq_nonneg _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hc).1 h1 j (Finset.mem_univ j)
      have h3 : (v i - v j) ^ 2 = 0 := by
        rcases mul_eq_zero.1 h2 with h4 | h4
        · exact absurd h4 hij.ne'
        · exact h4
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
      linarith
    · intro h
      funext i
      change ((diagonal (fun i => ∑ j, W i j) - W) *ᵥ v) i = 0
      rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec, dotProduct, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases (hnn i j).eq_or_lt with h0 | h0
      · rw [← h0]; ring
      · rw [h i j h0]; ring
