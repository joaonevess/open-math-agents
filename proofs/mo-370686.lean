import OMAStatements.S_mo_370686

open OMA.S_mo_370686 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370686.main) := by
  intro H
  let p : Bool → ℝ := fun x => if x = true then 1 else 0
  let K₁ : Bool → Bool → ℝ := fun _ _ => 1 / 2
  let K : Bool → Bool → ℝ := fun x b => if b = x then 1 else 0
  have hp : IsLaw p := by
    refine ⟨fun a => by cases a <;> simp [p], ?_⟩
    rw [tsum_fintype, Fintype.sum_bool]; simp [p]
  have hK₁ : ∀ x, IsLaw (K₁ x) := by
    intro x
    refine ⟨fun a => by simp [K₁], ?_⟩
    rw [tsum_fintype, Fintype.sum_bool]; simp [K₁]; norm_num
  have hK : ∀ x, IsLaw (K x) := by
    intro x
    refine ⟨fun a => by cases a <;> cases x <;> simp [K], ?_⟩
    rw [tsum_fintype, Fintype.sum_bool]; cases x <;> simp [K]
  obtain ⟨mix, hmix, hh⟩ := H Bool Bool p K₁ K₁ K hp hK₁ hK₁ hK
  have hq : ∀ z, mix * push p K₁ z + (1 - mix) * push p K₁ z = 1 / 2 := by
    intro z
    have : push p K₁ z = 1 / 2 := by
      unfold push
      rw [tsum_fintype, Fintype.sum_bool]; simp [p, K₁]
    rw [this]; ring
  have hq' : (fun z => mix * push p K₁ z + (1 - mix) * push p K₁ z) = fun _ => (1 : ℝ) / 2 :=
    funext hq
  have hhq : ∀ x z, 0 < p x → 0 < mix * push p K₁ z + (1 - mix) * push p K₁ z →
      divergence (K z) (push (fun z => mix * push p K₁ z + (1 - mix) * push p K₁ z) K) ≤
        divergence (K x) (push p K) := hh
  have key := hhq true true (by simp [p]) (by rw [hq]; norm_num)
  rw [hq'] at key
  have hpushq : push (fun _ => (1 : ℝ) / 2) K = fun _ => 1 / 2 := by
    funext b
    unfold push
    rw [tsum_fintype, Fintype.sum_bool]
    cases b <;> simp [K]
  have hpp : push p K = K true := by
    funext b
    unfold push
    rw [tsum_fintype, Fintype.sum_bool]
    cases b <;> simp [p, K]
  rw [hpushq, hpp] at key
  have hr : divergence (K true) (K true) = 0 := by
    unfold divergence
    rw [tsum_fintype, Fintype.sum_bool]
    simp [K]
  rw [hr] at key
  unfold divergence at key
  rw [tsum_fintype, Fintype.sum_bool] at key
  simp [K] at key
