import OMAStatements.S_mo_387185

namespace ZetaAux387185

open OMA.S_mo_387185

theorem A_eq (m : ℕ) (i : Fin m) (j : Fin (m+1)) :
    A m i j = (if j = Fin.castSucc i then (-2 : ℤ) else 0) + (if j = Fin.succ i then 1 else 0) := by
  unfold A
  have hne : Fin.castSucc i ≠ Fin.succ i := Fin.castSucc_lt_succ.ne
  by_cases h1 : j = Fin.castSucc i
  · have : j ≠ Fin.succ i := by
      rw [h1]; exact hne
    simp [h1, this, hne]
  · by_cases h2 : j = Fin.succ i
    · simp [h1, h2, hne.symm]
    · simp [h1, h2]

theorem mulVec_eq (m : ℕ) (v : Fin (m+1) → ℤ) (i : Fin m) :
    (A m).mulVec v i = v i.succ - 2 * v i.castSucc := by
  simp only [Matrix.mulVec, dotProduct, A_eq, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq']
  ring

theorem row_le (m : ℕ) (i : Fin m) :
    (Finset.univ.filter (fun j : Fin (m+1) => A m i j ≠ 0)).card ≤ 2 := by
  refine le_trans (Finset.card_le_card (t := {Fin.castSucc i, Fin.succ i}) ?_) Finset.card_le_two
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_eq] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra hc
  rcases not_or.1 hc with ⟨hc1, hc2⟩
  simp [hc1, hc2] at hj

theorem col_le (m : ℕ) (j : Fin (m+1)) :
    (Finset.univ.filter (fun i : Fin m => A m i j ≠ 0)).card ≤ 2 := by
  have h1 : (Finset.univ.filter (fun i : Fin m => j = Fin.castSucc i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.castSucc_injective _ (ha.symm.trans hb)
  have h2 : (Finset.univ.filter (fun i : Fin m => j = Fin.succ i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.succ_injective _ (ha.symm.trans hb)
  calc _ ≤ ((Finset.univ.filter (fun i : Fin m => j = Fin.castSucc i)) ∪
        (Finset.univ.filter (fun i : Fin m => j = Fin.succ i))).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_eq] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hc
        rcases not_or.1 hc with ⟨hc1, hc2⟩
        simp [hc1, hc2] at hi
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 := by omega

theorem kernel (m : ℕ) (v : Fin (m+1) → ℤ) (hv : (A m).mulVec v = 0) :
    v = v 0 • g m := by
  have step : ∀ i : Fin m, v i.succ = 2 * v i.castSucc := by
    intro i
    have := congrFun hv i
    rw [mulVec_eq] at this
    simpa [sub_eq_zero] using this
  have key : ∀ j : Fin (m+1), v j = 2 ^ (j : ℕ) * v 0 := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [step, ih]
      simp [pow_succ]
      ring
  funext j
  simp [g, key j, mul_comm]

theorem sumsq (m : ℕ) (v : Fin (m+1) → ℤ) (hv : (A m).mulVec v = 0) (hne : v ≠ 0) :
    (∑ i : Fin (m+1), (v i)^2) ≥ (4 : ℤ)^m := by
  have hk := kernel m v hv
  have hc : v 0 ≠ 0 := by
    intro h0
    apply hne
    rw [hk, h0]; simp
  have hlast : v (Fin.last m) = v 0 * 2 ^ m := by
    have := congrFun hk (Fin.last m)
    simp [g] at this
    rw [this]
  have hle : (v (Fin.last m)) ^ 2 ≤ ∑ i : Fin (m+1), (v i)^2 :=
    Finset.single_le_sum (f := fun i => (v i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  have hpos : 0 < (v 0) ^ 2 := by positivity
  have h4 : (4 : ℤ) ^ m = (2 ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hlast] at hle
  have : (v 0 * 2 ^ m) ^ 2 = (v 0) ^ 2 * (4 : ℤ) ^ m := by rw [h4]; ring
  rw [this] at hle
  have h4pos : (0 : ℤ) < 4 ^ m := by positivity
  nlinarith

theorem Ag (m : ℕ) : (A m).mulVec (g m) = 0 := by
  funext i
  rw [mulVec_eq]
  simp [g, pow_succ]
  ring

end ZetaAux387185

theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro m
  exact ⟨ZetaAux387185.row_le m, ZetaAux387185.col_le m,
    fun v hv => ⟨v 0, ZetaAux387185.kernel m v hv⟩, fun v hv hne => ZetaAux387185.sumsq m v hv hne,
    ZetaAux387185.Ag m⟩
