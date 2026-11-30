import OMAReductions.R_oeis_a103469_R1

namespace A8A103469

open OMA.S_oeis_a103469

open Classical in
/-- The first vertex of the forward orbit whose step leaves `[1, n]`, if there is one. -/
noncomputable def T (n m : ℕ) : Option ℕ :=
  if h : ∃ k, n < step (step^[k] m) then some (step^[Nat.find h] m) else none

lemma T_step (n m : ℕ) (hm : step m ≤ n) : T n m = T n (step m) := by
  have hiff : (∃ k, n < step (step^[k] m)) ↔ (∃ k, n < step (step^[k] (step m))) := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  unfold T
  by_cases h : ∃ k, n < step (step^[k] m)
  · have h2 := hiff.mp h
    rw [dif_pos h, dif_pos h2]
    have h0 : ¬ n < step (step^[0] m) := by simp; omega
    have hf : Nat.find h = Nat.find h2 + 1 := Nat.find_comp_succ h h2 h0
    rw [hf, Function.iterate_succ_apply]
  · rw [dif_neg h, dif_neg (fun h2 ↦ h (hiff.mpr h2))]

lemma T_root (n m : ℕ) (hm : n < step m) : T n m = some m := by
  have h : ∃ k, n < step (step^[k] m) := ⟨0, by simpa using hm⟩
  unfold T
  rw [dif_pos h]
  have : Nat.find h = 0 := (Nat.find_eq_zero h).mpr (by simpa using hm)
  rw [this]
  rfl

lemma orbit_one (k : ℕ) : step^[k] 1 = 1 ∨ step^[k] 1 = 2 ∨ step^[k] 1 = 4 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

lemma T_one (n : ℕ) (hn : 3 < n) : T n 1 = none := by
  unfold T
  rw [dif_neg]
  rintro ⟨k, hk⟩
  have s1 : step 1 = 4 := by decide
  have s2 : step 2 = 1 := by decide
  have s4 : step 4 = 2 := by decide
  rcases orbit_one k with h | h | h
  · rw [h, s1] at hk; omega
  · rw [h, s2] at hk; omega
  · rw [h, s4] at hk; omega

lemma const_walk {V β : Type*} {G : SimpleGraph V} {f : V → β}
    (h : ∀ u v, G.Adj u v → f u = f v) {u v : V} (p : G.Walk u v) : f u = f v := by
  induction p with
  | nil => rfl
  | cons hadj p ih => exact (h _ _ hadj).trans ih

lemma adj_const (n : ℕ) (i j : Fin n) (h : (graph n).Adj i j) :
    T n (i.val + 1) = T n (j.val + 1) := by
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨_, h | h⟩ := h
  · rw [T_step n _ (by rw [h]; omega), h]
  · have := T_step n (j.val + 1) (by rw [h]; omega)
    rw [h] at this
    exact this.symm

noncomputable def F (n : ℕ) : (graph n).ConnectedComponent → Option ℕ :=
  SimpleGraph.ConnectedComponent.lift (fun i ↦ T n (i.val + 1))
    (fun _ _ p _ ↦ const_walk (adj_const n) p)

theorem h1 : ∀ n : ℕ, 3 < n →
    n - (n / 2 + (((n - 1) / 3 + 1) / 2)) + 1 ≤ Nat.card (graph n).ConnectedComponent := by
  intro n hn
  classical
  set R := (Finset.range n).filter (fun i ↦ n < step (i + 1)) with hR
  set Cm := (Finset.range n).filter (fun i ↦ ¬ n < step (i + 1)) with hCm
  have hsplit : R.card + Cm.card = n := by
    rw [hR, hCm, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hCm_le : Cm.card ≤ n / 2 + ((n - 1) / 3 + 1) / 2 := by
    have hsub : Cm ⊆ (Finset.range (n / 2)).image (fun j ↦ 2 * j + 1) ∪
        (Finset.range (((n - 1) / 3 + 1) / 2)).image (fun j ↦ 2 * j) := by
      intro i hi
      rw [hCm, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hi1, hi2⟩ := hi
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      unfold step at hi2
      split_ifs at hi2 with he
      · rw [Nat.even_iff] at he
        left
        exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
      · rw [Nat.even_iff] at he
        right
        exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
    calc Cm.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ n / 2 + ((n - 1) / 3 + 1) / 2 :=
        add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
  set S : Finset (Option ℕ) := insert none (R.image (fun i ↦ some (i + 1))) with hS
  have hScard : S.card = R.card + 1 := by
    rw [hS, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
  have hSsub : (S : Set (Option ℕ)) ⊆ Set.range (F n) := by
    intro x hx
    rw [hS, Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · refine ⟨(graph n).connectedComponentMk ⟨0, by omega⟩, ?_⟩
      simp only [F, SimpleGraph.ConnectedComponent.lift_mk]
      exact T_one n hn
    · rw [Finset.coe_image, Set.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_coe, hR, Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨(graph n).connectedComponentMk ⟨i, hi.1⟩, ?_⟩
      simp only [F, SimpleGraph.ConnectedComponent.lift_mk]
      exact T_root n (i + 1) hi.2
  have hle : S.card ≤ Nat.card (graph n).ConnectedComponent := by
    rw [← Set.ncard_coe_finset]
    calc (S : Set (Option ℕ)).ncard ≤ (Set.range (F n)).ncard := Set.ncard_le_ncard hSsub
      _ = ((F n) '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (graph n).ConnectedComponent).ncard := Set.ncard_image_le
      _ = _ := Set.ncard_univ _
  omega

end A8A103469

theorem OMA.solution : OMA.R_oeis_a103469_R1.H1 := A8A103469.h1
