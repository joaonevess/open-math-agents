import OMAStatements.S_mo_263770

namespace ZetaAux
open OMA.S_mo_263770

/-- the subgroup of elements that are products of signed words in `B` -/
def wordSubgroup {G : Type*} [Group G] (B : Finset G) : Subgroup G where
  carrier := {x | ∃ w : List G, w.prod = x ∧ ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B}
  mul_mem' := by
    rintro a b ⟨wa, rfl, ha⟩ ⟨wb, rfl, hb⟩
    refine ⟨wa ++ wb, by simp, ?_⟩
    intro y hy
    rcases List.mem_append.1 hy with h | h
    exacts [ha y h, hb y h]
  one_mem' := ⟨[], by simp, by simp⟩
  inv_mem' := by
    rintro a ⟨w, rfl, hw⟩
    refine ⟨(w.map (fun x => x⁻¹)).reverse, (List.prod_inv_reverse w).symm, ?_⟩
    intro y hy
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rcases hw z hz with h | h
    · right
      simpa using h
    · left
      exact h

lemma word_exists {G : Type*} [Group G] (B : Finset G) (hB : Subgroup.closure (B : Set G) = ⊤)
    (x : G) : ∃ w : List G, w.prod = x ∧ ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B := by
  have hle : Subgroup.closure (B : Set G) ≤ wordSubgroup B := by
    rw [Subgroup.closure_le]
    intro y hy
    exact ⟨[y], by simp, by simp [Finset.mem_coe.1 hy]⟩
  rw [hB] at hle
  exact hle (Subgroup.mem_top x)

lemma wl_spec {G : Type*} [Group G] (B : Finset G) (hB : Subgroup.closure (B : Set G) = ⊤)
    (x : G) : ∃ w : List G, w.length = wordLength B x ∧ w.prod = x ∧
      ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B := by
  obtain ⟨w, hw1, hw2⟩ := word_exists B hB x
  have hne : {n : ℕ | ∃ w : List G, w.length = n ∧ w.prod = x ∧
      ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B}.Nonempty := ⟨w.length, w, rfl, hw1, hw2⟩
  exact Nat.sInf_mem hne

/-- elements that are products of at most `N` signed letters from `B` -/
def ball {G : Type*} [Group G] (B : Finset G) (N : ℕ) : Set G :=
  {x | ∃ w : List G, w.length ≤ N ∧ w.prod = x ∧ ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B}

lemma ball_finite {G : Type*} [Group G] (B : Finset G) : ∀ N, (ball B N).Finite := by
  have hT : {y : G | y ∈ B ∨ y⁻¹ ∈ B}.Finite := by
    have hs : {y : G | y ∈ B ∨ y⁻¹ ∈ B} ⊆ (B : Set G) ∪ (fun y => y⁻¹) '' (B : Set G) := by
      intro y hy
      rcases hy with h | h
      · exact Or.inl h
      · exact Or.inr ⟨y⁻¹, h, by simp⟩
    exact (B.finite_toSet.union (B.finite_toSet.image _)).subset hs
  intro N
  induction N with
  | zero =>
    refine (Set.finite_singleton (1 : G)).subset ?_
    rintro x ⟨w, hw, rfl, -⟩
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ N ih =>
    have hs : ball B (N + 1) ⊆
        {1} ∪ ⋃ y ∈ {y : G | y ∈ B ∨ y⁻¹ ∈ B}, (fun z => y * z) '' ball B N := by
      rintro x ⟨w, hw, rfl, hl⟩
      cases w with
      | nil => left; simp
      | cons a t =>
        right
        simp only [Set.mem_iUnion]
        refine ⟨a, hl a (by simp), t.prod, ⟨t, ?_, rfl, fun y hy => hl y (by simp [hy])⟩, by simp⟩
        simpa using hw
    exact ((Set.finite_singleton (1 : G)).union (hT.biUnion fun y _ => ih.image _)).subset hs

lemma mem_ball {G : Type*} [Group G] (B : Finset G) (hB : Subgroup.closure (B : Set G) = ⊤)
    (x : G) (N : ℕ) (h : wordLength B x ≤ N) : x ∈ ball B N := by
  obtain ⟨w, h1, h2, h3⟩ := wl_spec B hB x
  exact ⟨w, by omega, h2, h3⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_263770.main := by
  intro G _ B hB
  classical
  refine ⟨fun N => ∑ B' ∈ (ZetaAux.ball_finite B N).toFinset.powerset,
    ∑ b ∈ B, OMA.S_mo_263770.wordLength B' b, ?_⟩
  intro B' hB' b hb
  have hsub : B' ∈ (ZetaAux.ball_finite B (∑ x ∈ B', OMA.S_mo_263770.wordLength B x)).toFinset.powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    rw [Set.Finite.mem_toFinset]
    refine ZetaAux.mem_ball B hB x _ ?_
    exact Finset.single_le_sum (f := fun y => OMA.S_mo_263770.wordLength B y)
      (fun _ _ => Nat.zero_le _) hx
  calc OMA.S_mo_263770.wordLength B' b
      ≤ ∑ b ∈ B, OMA.S_mo_263770.wordLength B' b :=
        Finset.single_le_sum (f := fun b => OMA.S_mo_263770.wordLength B' b)
          (fun _ _ => Nat.zero_le _) hb
    _ ≤ ∑ B'' ∈ (ZetaAux.ball_finite B (∑ x ∈ B', OMA.S_mo_263770.wordLength B x)).toFinset.powerset,
          ∑ b ∈ B, OMA.S_mo_263770.wordLength B'' b :=
        Finset.single_le_sum
          (f := fun B'' => ∑ b ∈ B, OMA.S_mo_263770.wordLength B'' b)
          (fun _ _ => Nat.zero_le _) hsub
