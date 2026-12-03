import OMAStatements.S_mo_310129

open scoped BigOperators

namespace ZetaAux
open OMA.S_mo_310129

theorem key {n : ℕ} (allowed : Fin n → Finset (Fin n)) :
    subsetCount allowed = ((assignments allowed).card : ℤ) := by
  classical
  unfold subsetCount assignments
  have h1 : ∀ M : Finset (Fin n), (∏ i, (((allowed i).filter (· ∉ M)).card : ℤ)) =
      (((Fintype.piFinset allowed).filter fun f => ∀ i, f i ∉ M).card : ℤ) := by
    intro M
    rw [← Nat.cast_prod, ← Fintype.card_piFinset]
    congr 2
    ext f
    simp [Fintype.mem_piFinset, Finset.mem_filter, forall_and]
  simp_rw [h1]
  simp_rw [Finset.card_filter]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin n → Fin n,
      ∑ M ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ M.card * (if ∀ i, f i ∉ M then (1 : ℤ) else 0) =
      if (∀ j, ∃ i, f i = j) then 1 else 0 := by
    intro f
    have h3 : ∀ M : Finset (Fin n), (-1 : ℤ) ^ M.card * (if ∀ i, f i ∉ M then (1 : ℤ) else 0) =
        if M ∈ (Finset.univ \ Finset.univ.image f).powerset then (-1 : ℤ) ^ M.card else 0 := by
      intro M
      by_cases h : ∀ i, f i ∉ M
      · have : M ∈ (Finset.univ \ Finset.univ.image f).powerset := by
          rw [Finset.mem_powerset]
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
          intro i hi
          exact h i (hi ▸ hx)
        simp [h, this]
      · have : M ∉ (Finset.univ \ Finset.univ.image f).powerset := by
          rw [Finset.mem_powerset]
          intro hsub
          apply h
          intro i hi
          have := hsub hi
          simp at this
        simp [h, this]
    simp_rw [h3]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.powerset_mono.2 Finset.sdiff_subset),
      Finset.sum_powerset_neg_one_pow_card]
    congr 1
    apply propext
    rw [Finset.sdiff_eq_empty_iff_subset]
    constructor
    · intro h j
      simpa using h (Finset.mem_univ j)
    · intro h j _
      simpa using h j
  rw [Finset.sum_congr rfl (fun f _ => h2 f)]

theorem force_eq {n : ℕ} (allowed : Fin n → Finset (Fin n)) (piece rank : Fin n) :
    assignments (forceRank allowed piece rank) =
      (assignments allowed).filter (fun f => f piece = rank) := by
  ext f
  simp only [assignments, forceRank, Fintype.mem_piFinset, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => (h1 i).1, ?_⟩, (h1 piece).2 rfl⟩
    intro j
    obtain ⟨i, hi⟩ := h2 j
    exact ⟨i, hi⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i => ⟨h1 i, fun hi => hi ▸ h3⟩, ?_⟩
    intro j
    obtain ⟨i, hi⟩ := h2 j
    exact ⟨i, hi⟩

theorem final : ∀ (n : ℕ) (allowed : Fin n → Finset (Fin n)) (piece rank : Fin n),
    (assignments allowed).Nonempty →
      (((assignments allowed).filter (fun f => f piece = rank)).card : ℚ) /
          (assignments allowed).card =
        (subsetCount (forceRank allowed piece rank) : ℚ) / subsetCount allowed := by
  intro n allowed piece rank _
  rw [key allowed, key, force_eq]
  push_cast
  rfl

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_310129.main := ZetaAux.final
