import OMAStatements.S_mo_490052

namespace ZetaAux
open OMA.S_mo_490052

theorem one_mem_pp {k : ℕ} (l : List (Fin k → Set ℚ)) : (1 : ℚ) ∈ prefixProducts l := by
  cases l with
  | nil => simp [prefixProducts]
  | cons row tail => simp [prefixProducts]

theorem step {k r : ℕ} (T : Fin k → Set ℚ) (hT : ∀ c, Thick (T c))
    (tail : List (Fin k → Set ℚ)) (htail : compatible r T tail)
    (hfin : (prefixProducts tail).Finite) (hz : (0 : ℚ) ∉ prefixProducts tail) :
    ∃ row : Fin k → Set ℚ, compatible r T (row :: tail) ∧
      (prefixProducts (row :: tail)).Finite ∧ (0 : ℚ) ∉ prefixProducts (row :: tail) := by
  classical
  set F : Finset ℚ := (Finset.Icc 1 r ×ˢ hfin.toFinset).image
    (fun p : ℕ × ℚ => (p.1 : ℚ) * p.2) with hF
  have hF0 : (0 : ℚ) ∉ F := by
    intro h
    rw [hF, Finset.mem_image] at h
    obtain ⟨⟨s, y⟩, hmem, h0⟩ := h
    rw [Finset.mem_product, Finset.mem_Icc, Set.Finite.mem_toFinset] at hmem
    have hs : (s : ℚ) ≠ 0 := by
      have : 1 ≤ s := hmem.1.1
      positivity
    have hy : y ≠ 0 := fun h => hz (h ▸ hmem.2)
    exact mul_ne_zero hs hy h0
  choose t ht0 ht using fun c => (hT c).2 F hF0
  have hFmem : ∀ c (s : ℕ), 1 ≤ s → s ≤ r → ∀ y ∈ prefixProducts tail, (s : ℚ) * y * t c ∈ T c := by
    intro c s hs1 hsr y hy
    apply ht c
    rw [hF, Finset.mem_image]
    exact ⟨(s, y), by simp [Finset.mem_product, hs1, hsr, hy], rfl⟩
  let row : Fin k → Set ℚ := fun c => (fun s : ℕ => t c * s) '' Set.Icc 1 r
  have hrow : ∀ c x, x ∈ row c ↔ ∃ s : ℕ, 1 ≤ s ∧ s ≤ r ∧ x = t c * s := by
    intro c x
    simp only [row, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨s, h1, h2, rfl⟩
    · rintro ⟨s, h1, h2, rfl⟩; exact ⟨s, ⟨h1, h2⟩, rfl⟩
  have hsub : ∀ c, row c ⊆ T c := by
    intro c x hx
    obtain ⟨s, h1, h2, rfl⟩ := (hrow c x).mp hx
    have := hFmem c s h1 h2 1 (one_mem_pp tail)
    simpa [mul_comm] using this
  refine ⟨row, ⟨fun c => ⟨?_, hsub c, ?_⟩, htail⟩, ?_, ?_⟩
  · refine ⟨fun _ => t c, fun I hI => ?_⟩
    rw [hrow]
    refine ⟨I.card, Finset.card_pos.mpr hI, ?_, ?_⟩
    · calc I.card ≤ Fintype.card (Fin r) := Finset.card_le_univ I
        _ = r := Fintype.card_fin r
    · simp [mul_comm]
  · intro x hx y hy
    obtain ⟨s, h1, h2, rfl⟩ := (hrow c x).mp hx
    have := hFmem c s h1 h2 y hy
    convert this using 1
    ring
  · have : prefixProducts (row :: tail) ⊆
        insert 1 (⋃ c, Set.image2 (· * ·) (row c) (prefixProducts tail)) := by
      intro z hz
      simp only [prefixProducts, Set.mem_setOf_eq] at hz
      rcases hz with rfl | ⟨c, x, hx, y, hy, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨c, Set.mem_image2.mpr ⟨x, hx, y, hy, rfl⟩⟩)
    refine Set.Finite.subset (Set.Finite.insert _ (Set.finite_iUnion fun c => ?_)) this
    exact Set.Finite.image2 _ ((Set.finite_Icc 1 r).image _) hfin
  · intro h0
    simp only [prefixProducts, Set.mem_setOf_eq] at h0
    rcases h0 with h0 | ⟨c, x, hx, y, hy, h0⟩
    · exact one_ne_zero h0.symm
    · have hx0 : x ≠ 0 := fun h => (hT c).1 (h ▸ hsub c hx)
      have hy0 : y ≠ 0 := fun h => hz (h ▸ hy)
      exact mul_ne_zero hx0 hy0 h0.symm

end ZetaAux

namespace ZetaAux
open OMA.S_mo_490052

theorem build {k : ℕ} (r : ℕ) (T : Fin k → Set ℚ) (hT : ∀ c, Thick (T c)) (N : ℕ) :
    ∃ rows : List (Fin k → Set ℚ), rows.length = N ∧ compatible r T rows ∧
      (prefixProducts rows).Finite ∧ (0 : ℚ) ∉ prefixProducts rows := by
  induction N with
  | zero =>
    refine ⟨[], rfl, trivial, ?_, ?_⟩
    · simp [prefixProducts]
    · simp [prefixProducts]
  | succ N ih =>
    obtain ⟨tail, hl, hc, hf, hz⟩ := ih
    obtain ⟨row, h1, h2, h3⟩ := step T hT tail hc hf hz
    exact ⟨row :: tail, by simp [hl], h1, h2, h3⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_490052.main := by
  intro k r N T hT
  obtain ⟨rows, hl, hc, -, -⟩ := ZetaAux.build r T hT N
  exact ⟨rows, hl, hc⟩
