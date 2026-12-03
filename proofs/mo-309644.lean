import OMAStatements.S_mo_309644

namespace ZetaAux309644

open OMA.S_mo_309644 Set

theorem stage_succ {α : Type} (step : Set (Set α) → Set (Set α)) (j : ℕ) :
    stage step (j + 1) = stage step j ∪ step (stage step j) := rfl

theorem stage_mono {α : Type} (step : Set (Set α) → Set (Set α)) : Monotone (stage step) :=
  monotone_nat_of_le_succ (fun j => by rw [stage_succ]; exact subset_union_left)

theorem stage_stable {α : Type} (step : Set (Set α) → Set (Set α)) {j : ℕ}
    (h : stage step (j + 1) = stage step j) : ∀ k, j ≤ k → stage step k = stage step j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [stage_succ, ih, ← stage_succ, h]

theorem outputs_iUnion_subset {α : Type} {n : ℕ} (f : (Fin n → Set α) → Set α) :
    outputs f (⋃ j, stage (outputs f) j) ⊆ ⋃ j, stage (outputs f) j := by
  rintro v ⟨z, hz, rfl⟩
  have : ∀ i, ∃ j, z i ∈ stage (outputs f) j := fun i => mem_iUnion.1 (hz i)
  choose J hJ using this
  have hN : ∀ i, z i ∈ stage (outputs f) (Finset.univ.sup J) := fun i =>
    stage_mono _ (Finset.le_sup (Finset.mem_univ i)) (hJ i)
  exact mem_iUnion.2 ⟨Finset.univ.sup J + 1, Or.inr ⟨z, hN, rfl⟩⟩

theorem part1 (α : Type) (n : ℕ) (f : (Fin n → Set α) → Set α) :
    terminates (outputs f) ↔
      Infinite α ∨ stage (outputs f) (Nat.card α + 1) = stage (outputs f) (Nat.card α) := by
  constructor
  · rintro (⟨hfin, j, hj, h⟩ | ⟨hinf, _⟩)
    · right
      have h1 := stage_stable _ h (Nat.card α) hj
      have h2 := stage_stable _ h (Nat.card α + 1) (by omega)
      rw [h1, h2]
    · left; exact hinf
  · rintro (hinf | h)
    · right; exact ⟨hinf, outputs_iUnion_subset f⟩
    · by_cases hi : Infinite α
      · right; exact ⟨hi, outputs_iUnion_subset f⟩
      · left; exact ⟨not_infinite_iff_finite.1 hi, Nat.card α, le_rfl, h⟩

def idf : (Fin 1 → Set Unit) → Set Unit := fun _ => ∅

theorem empty_mem_stage1 : (∅ : Set Unit) ∈ stage (outputs idf) 1 :=
  Or.inr ⟨fun _ => {()}, fun _ => ⟨(), rfl⟩, rfl⟩

theorem unit_term : terminates (outputs idf) := by
  left
  refine ⟨inferInstance, 1, by simp, ?_⟩
  rw [stage_succ]
  apply union_eq_left.2
  rintro v ⟨z, hz, rfl⟩
  exact empty_mem_stage1

theorem part3 : ¬ ∀ α : Type, Cardinal.mk (obtainable α) = Cardinal.mk α := by
  intro h
  have h1 := h Unit
  have hE : (∅ : Set Unit) ∈ obtainable Unit := ⟨1, idf, unit_term, 1, empty_mem_stage1⟩
  have hU : ({()} : Set Unit) ∈ obtainable Unit := ⟨1, idf, unit_term, 0, ⟨(), rfl⟩⟩
  have h2 : Cardinal.mk Unit = 1 := Cardinal.mk_eq_one Unit
  rw [h2] at h1
  have hs : Subsingleton (obtainable Unit) := Cardinal.le_one_iff_subsingleton.1 h1.le
  have := hs.elim ⟨∅, hE⟩ ⟨{()}, hU⟩
  exact (Set.singleton_ne_empty ()) (congrArg Subtype.val this).symm

/-! Part 2: a counterexample on `Fin 3`. -/

open scoped Classical in
noncomputable def Ff (s : Set (Fin 3)) : Set (Fin 3) :=
  if (0 ∈ s ∧ 1 ∉ s ∧ 2 ∉ s) then ∅
  else if (0 ∈ s ∧ 1 ∈ s ∧ 2 ∉ s) then {0, 2} else {0}

open scoped Classical in
noncomputable def Gg (s : Set (Fin 3)) : Set (Fin 3) :=
  if (0 ∉ s ∧ 1 ∉ s ∧ 2 ∉ s) then {0, 1}
  else if (0 ∈ s ∧ 1 ∉ s ∧ 2 ∈ s) then {1, 2} else {0}

noncomputable def ff : (Fin 1 → Set (Fin 3)) → Set (Fin 3) := fun z => Ff (z 0)
noncomputable def gg : (Fin 1 → Set (Fin 3)) → Set (Fin 3) := fun z => Gg (z 0)

open scoped Classical in
noncomputable def rk (s : Set (Fin 3)) : ℕ :=
  if (0 ∈ s ∧ 1 ∉ s ∧ 2 ∉ s) ∨ (0 ∉ s ∧ 1 ∈ s ∧ 2 ∉ s) ∨ (0 ∉ s ∧ 1 ∉ s ∧ 2 ∈ s) then 0
  else if (0 ∉ s ∧ 1 ∉ s ∧ 2 ∉ s) then 1
  else if (0 ∈ s ∧ 1 ∈ s ∧ 2 ∉ s) then 2
  else if (0 ∈ s ∧ 1 ∉ s ∧ 2 ∈ s) then 3
  else if (0 ∉ s ∧ 1 ∈ s ∧ 2 ∈ s) then 4 else 5

theorem rk_Ff (s : Set (Fin 3)) : rk (Ff s) ≤ rk s + 1 := by
  by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
    by_cases h2 : (2 : Fin 3) ∈ s <;> simp [rk, Ff, h0, h1, h2]

theorem rk_Gg (s : Set (Fin 3)) : rk (Gg s) ≤ rk s + 1 := by
  by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
    by_cases h2 : (2 : Fin 3) ∈ s <;> simp [rk, Gg, h0, h1, h2]

theorem rk_single (a : Fin 3) : rk ({a} : Set (Fin 3)) = 0 := by
  fin_cases a <;> simp [rk]

theorem rk_stage (k : ℕ) : ∀ s ∈ stage (joint ff gg) k, rk s ≤ k := by
  induction k with
  | zero =>
    rintro s ⟨a, rfl⟩
    simp [rk_single]
  | succ k ih =>
    rintro s (hs | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact (ih s hs).trans (Nat.le_succ k)
    · exact (rk_Ff _).trans (Nat.succ_le_succ (ih _ (hz 0)))
    · exact (rk_Gg _).trans (Nat.succ_le_succ (ih _ (hz 0)))

theorem Ff_mem (k : ℕ) (t : Set (Fin 3)) (ht : t ∈ stage (joint ff gg) k) :
    Ff t ∈ stage (joint ff gg) (k + 1) :=
  Or.inr (Or.inl ⟨fun _ => t, fun _ => ht, rfl⟩)

theorem Gg_mem (k : ℕ) (t : Set (Fin 3)) (ht : t ∈ stage (joint ff gg) k) :
    Gg t ∈ stage (joint ff gg) (k + 1) :=
  Or.inr (Or.inr ⟨fun _ => t, fun _ => ht, rfl⟩)

theorem ne_of_rk (k : ℕ) (x : Set (Fin 3)) (hx : x ∈ stage (joint ff gg) (k + 1))
    (hr : rk x = k + 1) : stage (joint ff gg) (k + 1) ≠ stage (joint ff gg) k := by
  intro h
  have := rk_stage k x (h ▸ hx)
  omega

theorem Ff0 : Ff {0} = ∅ := by simp [Ff]
theorem Gg1 : Gg ∅ = {0, 1} := by simp [Gg]
theorem Ff2 : Ff {0, 1} = {0, 2} := by simp [Ff]
theorem Gg3 : Gg {0, 2} = {1, 2} := by simp [Gg]

theorem joint_not_term : ¬ terminates (joint ff gg) := by
  rintro (⟨_, j, hj, h⟩ | ⟨hi, _⟩)
  · have hj3 : j ≤ 3 := by simpa using hj
    have s0 : ({0} : Set (Fin 3)) ∈ stage (joint ff gg) 0 := ⟨0, rfl⟩
    have m1 : (∅ : Set (Fin 3)) ∈ stage (joint ff gg) 1 := by
      have := Ff_mem 0 _ s0; rwa [Ff0] at this
    have m2 : ({0, 1} : Set (Fin 3)) ∈ stage (joint ff gg) 2 := by
      have := Gg_mem 1 _ m1; rwa [Gg1] at this
    have m3 : ({0, 2} : Set (Fin 3)) ∈ stage (joint ff gg) 3 := by
      have := Ff_mem 2 _ m2; rwa [Ff2] at this
    have m4 : ({1, 2} : Set (Fin 3)) ∈ stage (joint ff gg) 4 := by
      have := Gg_mem 3 _ m3; rwa [Gg3] at this
    interval_cases j
    · exact ne_of_rk 0 _ m1 (by simp [rk]) h
    · exact ne_of_rk 1 _ m2 (by simp [rk]) h
    · exact ne_of_rk 2 _ m3 (by simp [rk]) h
    · exact ne_of_rk 3 _ m4 (by simp [rk]) h
  · exact (not_finite (Fin 3)) |>.elim

theorem Ff_one : Ff {1} = {0} := by simp [Ff]
theorem Ff_two : Ff {2} = {0} := by simp [Ff]
theorem Ff_empty : Ff ∅ = {0} := by simp [Ff]
theorem Gg_single (a : Fin 3) : Gg {a} = {0} := by
  rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a with rfl | rfl | rfl <;> simp [Gg]

theorem f_class : ∀ t ∈ stage (outputs ff) 1, (∃ a, t = {a}) ∨ t = ∅ := by
  rintro t (⟨a, rfl⟩ | ⟨z, hz, rfl⟩)
  · exact Or.inl ⟨a, rfl⟩
  · obtain ⟨a, ha⟩ := hz 0
    show (∃ b, Ff (z 0) = {b}) ∨ Ff (z 0) = ∅
    rw [← ha]
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a with rfl | rfl | rfl
    · exact Or.inr Ff0
    · exact Or.inl ⟨0, Ff_one⟩
    · exact Or.inl ⟨0, Ff_two⟩

theorem f_term : terminates (outputs ff) := by
  left
  refine ⟨inferInstance, 1, by simp, ?_⟩
  rw [stage_succ]
  apply union_eq_left.2
  rintro v ⟨z, hz, rfl⟩
  have h0 : ∀ t ∈ stage (outputs ff) 0, Ff t ∈ stage (outputs ff) 1 := fun t ht =>
    Or.inr ⟨fun _ => t, fun _ => ht, rfl⟩
  show Ff (z 0) ∈ _
  rcases f_class _ (hz 0) with ⟨a, ha⟩ | ha
  · rw [ha]; exact h0 _ ⟨a, rfl⟩
  · rw [ha, Ff_empty]; exact Or.inl ⟨0, rfl⟩

theorem g_term : terminates (outputs gg) := by
  left
  refine ⟨inferInstance, 0, by simp, ?_⟩
  rw [stage_succ]
  apply union_eq_left.2
  rintro v ⟨z, hz, rfl⟩
  obtain ⟨a, ha⟩ := hz 0
  show Gg (z 0) ∈ seed (Fin 3)
  rw [← ha, Gg_single]
  exact ⟨0, rfl⟩

end ZetaAux309644

theorem OMA.solution : type_of% @OMA.S_mo_309644.main :=
  ⟨ZetaAux309644.part1,
    fun h => ZetaAux309644.joint_not_term
      (h (Fin 3) 1 1 ZetaAux309644.ff ZetaAux309644.gg ZetaAux309644.f_term
        ZetaAux309644.g_term),
    ZetaAux309644.part3⟩
