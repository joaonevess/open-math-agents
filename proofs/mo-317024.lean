import OMAStatements.S_mo_317024

namespace ZetaAux

open OMA.S_mo_317024
open Finset

theorem mem_motifs {m : ℕ} {s : Finset ℕ} :
    s ∈ motifs m ↔ s ⊆ Icc 1 m ∧ ∀ j ∈ s, j + 1 ∉ s := by
  simp [motifs]

theorem motifs_zero : motifs 0 = {∅} := by
  ext s
  simp only [mem_motifs, mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    have := mem_Icc.mp (h hj)
    omega
  · rintro rfl
    simp

theorem motifs_one : motifs 1 = {∅, {1}} := by
  ext s
  simp only [mem_motifs, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    by_cases h1 : 1 ∈ s
    · right
      apply Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, ?_⟩
      intro j hj
      have := mem_Icc.mp (h hj)
      omega
    · left
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      have := mem_Icc.mp (h hj)
      have : j = 1 := by omega
      exact h1 (this ▸ hj)
  · rintro (rfl | rfl)
    · simp
    · refine ⟨by simp, ?_⟩
      intro j hj
      simp at hj
      simp [hj]

theorem motifs_succ_succ (m : ℕ) :
    motifs (m + 2) = motifs (m + 1) ∪ (motifs m).image (insert (m + 2)) := by
  ext s
  simp only [mem_union, mem_image, mem_motifs]
  constructor
  · rintro ⟨hsub, hnc⟩
    by_cases h : m + 2 ∈ s
    · right
      refine ⟨s.erase (m + 2), ⟨?_, ?_⟩, Finset.insert_erase h⟩
      · intro j hj
        rw [mem_erase] at hj
        have := hsub hj.2
        rw [mem_Icc] at this ⊢
        have h1 : j ≠ m + 1 := by
          rintro rfl
          exact hnc _ hj.2 h
        omega
      · intro j hj hj1
        rw [mem_erase] at hj hj1
        exact hnc j hj.2 hj1.2
    · left
      refine ⟨?_, hnc⟩
      intro j hj
      have h3 := hsub hj
      rw [mem_Icc] at h3 ⊢
      have : j ≠ m + 2 := fun h' => h (h' ▸ hj)
      omega
  · rintro (⟨hsub, hnc⟩ | ⟨t, ⟨hsub, hnc⟩, rfl⟩)
    · refine ⟨fun j hj => ?_, hnc⟩
      have := hsub hj
      rw [mem_Icc] at this ⊢
      omega
    · refine ⟨?_, ?_⟩
      · intro j hj
        rw [mem_insert] at hj
        rcases hj with rfl | hj
        · rw [mem_Icc]; omega
        · have := hsub hj
          rw [mem_Icc] at this ⊢
          omega
      · intro j hj hj1
        rw [mem_insert] at hj hj1
        have hts : ∀ k ∈ t, 1 ≤ k ∧ k ≤ m := fun k hk => mem_Icc.mp (hsub hk)
        rcases hj with rfl | hj
        · rcases hj1 with h | h
          · omega
          · have := hts _ h; omega
        · rcases hj1 with h | h
          · have := hts _ hj; omega
          · exact hnc j hj h

theorem energy_insert (N a : ℕ) (s : Finset ℕ) (h : a ∉ s) :
    energy N (insert a s) = a * (N - a) + energy N s := by
  simp [energy, Finset.sum_insert h]

theorem signature_insert (N a : ℕ) (s : Finset ℕ) (h : a ∉ s) :
    signature N (insert a s) = min a (N - a) ::ₘ signature N s := by
  simp [signature, Finset.insert_val_of_notMem h]

def fiber (N m e : ℕ) : Finset (Finset ℕ) := (motifs m).filter (fun s => energy N s = e)

theorem notMem_of_motifs {m a : ℕ} (h : m < a) {s : Finset ℕ} (hs : s ∈ motifs m) : a ∉ s :=
  fun ha => by
    have := mem_Icc.mp ((mem_motifs.mp hs).1 ha)
    omega

theorem fiber_succ_succ (N m e : ℕ) :
    fiber N (m + 2) e = fiber N (m + 1) e ∪
      (if (m + 2) * (N - (m + 2)) ≤ e then
        (fiber N m (e - (m + 2) * (N - (m + 2)))).image (insert (m + 2)) else ∅) := by
  ext s
  simp only [fiber, mem_filter, mem_union, motifs_succ_succ, mem_image]
  split_ifs with hw
  · simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨hs | ⟨t, ht, rfl⟩, he⟩
      · exact Or.inl ⟨hs, he⟩
      · right
        refine ⟨t, ⟨ht, ?_⟩, rfl⟩
        have := energy_insert N (m + 2) t (notMem_of_motifs (by omega) ht)
        omega
    · rintro (⟨hs, he⟩ | ⟨t, ⟨ht, he⟩, rfl⟩)
      · exact ⟨Or.inl hs, he⟩
      · refine ⟨Or.inr ⟨t, ht, rfl⟩, ?_⟩
        rw [energy_insert N (m + 2) t (notMem_of_motifs (by omega) ht)]
        omega
  · simp only [Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨hs | ⟨t, ht, rfl⟩, he⟩
      · exact ⟨hs, he⟩
      · exfalso
        have := energy_insert N (m + 2) t (notMem_of_motifs (by omega) ht)
        omega
    · rintro ⟨hs, he⟩
      exact ⟨Or.inl hs, he⟩

theorem part1 (N : ℕ) : ∀ m e, counts N m e = (fiber N m e).card ∧
    classes N m e = (fiber N m e).image (signature N) := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih e
  rcases m with _ | _ | m
  · have hf : fiber N 0 e = if 0 = e then {∅} else ∅ := by
      simp only [fiber, motifs_zero, Finset.filter_singleton]
      have : energy N ∅ = 0 := by simp [energy]
      rw [this]
    rw [hf]
    by_cases he : e = 0
    · subst he
      simp [counts, classes, signature]
    · have he' : (0 : ℕ) ≠ e := fun h => he h.symm
      simp [counts, classes, he, he']
  · have hf : fiber N 1 e = (if e = 0 then {∅} else ∅) ∪
        (if e = N - 1 then {{1}} else ∅) := by
      ext s
      simp only [fiber, motifs_one, mem_filter, mem_insert, mem_singleton, mem_union]
      by_cases h0 : e = 0 <;> by_cases h1 : e = N - 1 <;> simp [h0, h1, energy] <;> aesop
    rw [hf]
    by_cases h0 : e = 0 <;> by_cases h1 : e = N - 1 <;>
      simp [counts, classes, h0, h1, signature] <;> aesop
  · obtain ⟨h1, h2⟩ := ih (m + 1) (by omega) e
    rw [fiber_succ_succ]
    by_cases hle : (m + 2) * (N - (m + 2)) ≤ e
    · obtain ⟨h3, h4⟩ := ih m (by omega) (e - (m + 2) * (N - (m + 2)))
      have hdisj : Disjoint (fiber N (m + 1) e)
          ((fiber N m (e - (m + 2) * (N - (m + 2)))).image (insert (m + 2))) := by
        rw [Finset.disjoint_left]
        intro s hs hs'
        rw [mem_image] at hs'
        obtain ⟨t, ht, rfl⟩ := hs'
        have := (mem_motifs.mp (mem_filter.mp hs).1).1 (mem_insert_self (m + 2) t)
        rw [mem_Icc] at this
        omega
      have hinj : Set.InjOn (insert (m + 2))
          (fiber N m (e - (m + 2) * (N - (m + 2))) : Set (Finset ℕ)) := by
        intro s hs t ht hst
        have hs' := notMem_of_motifs (by omega : m < m + 2) (mem_filter.mp hs).1
        have ht' := notMem_of_motifs (by omega : m < m + 2) (mem_filter.mp ht).1
        have := congrArg (fun u => u.erase (m + 2)) hst
        simpa [Finset.erase_insert hs', Finset.erase_insert ht'] using this
      rw [if_pos hle]
      constructor
      · simp only [counts, if_pos hle]
        rw [h1, h3, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
      · simp only [classes, if_pos hle]
        rw [h2, h4, Finset.image_union, Finset.image_image, Finset.image_image]
        congr 1
        apply Finset.image_congr
        intro t ht
        simp only [Function.comp]
        rw [signature_insert N (m + 2) t (notMem_of_motifs (by omega) (mem_filter.mp ht).1)]
    · rw [if_neg hle, Finset.union_empty]
      constructor
      · simp only [counts, if_neg hle, add_zero]; exact h1
      · simp only [classes, if_neg hle, Finset.union_empty]; exact h2

theorem part2 (N : ℕ) (s : Finset ℕ) (hs : s ∈ motifs (N - 1)) : energy N s ≤ N ^ 3 := by
  have hsub := (mem_motifs.mp hs).1
  have hcard : s.card ≤ N := by
    calc s.card ≤ (Icc 1 (N - 1)).card := Finset.card_le_card hsub
      _ = N - 1 := by simp
      _ ≤ N := Nat.sub_le N 1
  have hterm : ∀ j ∈ s, j * (N - j) ≤ N * N := by
    intro j hj
    have := mem_Icc.mp (hsub hj)
    exact Nat.mul_le_mul (by omega) (Nat.sub_le N j)
  calc energy N s ≤ s.card • (N * N) := Finset.sum_le_card_nsmul s _ _ hterm
    _ = s.card * (N * N) := smul_eq_mul _ _
    _ ≤ N * (N * N) := Nat.mul_le_mul_right _ hcard
    _ = N ^ 3 := by ring

theorem part3 (N : ℕ) :
    collisionCounts N =
      ((((motifs (N - 1)).image (energy N)).filter
          (fun e => 2 ≤ (fiber N (N - 1) e).card)).card,
       (((motifs (N - 1)).image (energy N)).filter
          (fun e => 2 ≤ ((fiber N (N - 1) e).image (signature N)).card)).card) := by
  have hE : ∀ e, 2 ≤ (fiber N (N - 1) e).card →
      e ∈ (motifs (N - 1)).image (energy N) ∧ e < N ^ 3 + 1 := by
    intro e he
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (fiber N (N - 1) e).card)
    rw [fiber, mem_filter] at hs
    refine ⟨mem_image.mpr ⟨s, hs.1, hs.2⟩, ?_⟩
    have := part2 N s hs.1
    omega
  have h1 : (Finset.range (N ^ 3 + 1)).filter (fun e => 2 ≤ counts N (N - 1) e) =
      ((motifs (N - 1)).image (energy N)).filter
        (fun e => 2 ≤ (fiber N (N - 1) e).card) := by
    ext e
    simp only [mem_filter, mem_range]
    rw [(part1 N (N - 1) e).1]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨(hE e h).1, h⟩
    · rintro ⟨_, h⟩
      exact ⟨(hE e h).2, h⟩
  have h2 : (Finset.range (N ^ 3 + 1)).filter (fun e => 2 ≤ (classes N (N - 1) e).card) =
      ((motifs (N - 1)).image (energy N)).filter
        (fun e => 2 ≤ ((fiber N (N - 1) e).image (signature N)).card) := by
    ext e
    simp only [mem_filter, mem_range]
    rw [(part1 N (N - 1) e).2]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨(hE e (le_trans h Finset.card_image_le)).1, h⟩
    · rintro ⟨_, h⟩
      exact ⟨(hE e (le_trans h Finset.card_image_le)).2, h⟩
  unfold collisionCounts
  simp only [h1, h2]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_317024.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N m e fib
    exact ZetaAux.part1 N m e
  · intro N s hs
    exact ZetaAux.part2 N s hs
  · intro N M E F
    exact ZetaAux.part3 N
  · intro N x y hx hy
    omega
