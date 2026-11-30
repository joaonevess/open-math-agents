import OMAReductions.R_mo_418507_R1

namespace A7MO418507

open Finset OMA.S_mo_418507

lemma B_lower (k a b : ℕ) (ha : Even a) (hb : Even b) :
    k.choose a * k.choose b ≤ (B k 2 (a + b)).card := by
  classical
  let g : Finset (Fin k) × Finset (Fin k) → Finset (Fin k × Fin 2) :=
    fun XY => XY.1 ×ˢ {0} ∪ XY.2 ×ˢ {1}
  have hcol0 : ∀ XY : Finset (Fin k) × Finset (Fin k),
      (g XY).filter (fun p => p.2 = 0) = XY.1 ×ˢ {0} := by
    intro XY
    ext ⟨r, c⟩
    fin_cases c <;> simp [g]
  have hcol1 : ∀ XY : Finset (Fin k) × Finset (Fin k),
      (g XY).filter (fun p => p.2 = 1) = XY.2 ×ˢ {1} := by
    intro XY
    ext ⟨r, c⟩
    fin_cases c <;> simp [g]
  have hdisj : ∀ XY : Finset (Fin k) × Finset (Fin k),
      Disjoint (XY.1 ×ˢ ({0} : Finset (Fin 2))) (XY.2 ×ˢ {1}) := by
    intro XY
    rw [Finset.disjoint_left]
    rintro ⟨r, c⟩ h1 h2
    simp at h1 h2
    rw [← h1.2] at h2
    exact absurd h2.2 (by decide)
  have hsub : ((powersetCard a univ) ×ˢ (powersetCard b univ)).image g ⊆ B k 2 (a + b) := by
    intro S hS
    obtain ⟨XY, hXY, rfl⟩ := Finset.mem_image.1 hS
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hXY
    simp only [B, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · simp only [g]
      rw [Finset.card_union_of_disjoint (hdisj XY), Finset.card_product, Finset.card_product,
        hXY.1.2, hXY.2.2]
      simp
    · intro c
      fin_cases c
      · simp only [Fin.zero_eta]
        rw [hcol0, Finset.card_product, hXY.1.2]
        simpa using ha
      · simp only [Fin.mk_one]
        rw [hcol1, Finset.card_product, hXY.2.2]
        simpa using hb
  have hinj : Set.InjOn g ↑((powersetCard a (univ : Finset (Fin k))) ×ˢ
      (powersetCard b (univ : Finset (Fin k)))) := by
    intro XY _ XY' _ h
    have h0 := hcol0 XY
    have h1 := hcol1 XY
    rw [h, hcol0] at h0
    rw [h, hcol1] at h1
    have e0 : XY.1 = XY'.1 := by
      ext r
      have := congrArg (fun T => (r, (0 : Fin 2)) ∈ T) h0
      simpa using this.symm
    have e1 : XY.2 = XY'.2 := by
      ext r
      have := congrArg (fun T => (r, (1 : Fin 2)) ∈ T) h1
      simpa using this.symm
    exact Prod.ext e0 e1
  calc k.choose a * k.choose b
      = ((powersetCard a (univ : Finset (Fin k))) ×ˢ (powersetCard b univ)).card := by
        simp [Finset.card_product, Finset.card_powersetCard]
    _ = (((powersetCard a univ) ×ˢ (powersetCard b univ)).image g).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma A_upper (k h : ℕ) : (A k 2 (h + h)).card ≤ k.choose h := by
  classical
  have hsub : A k 2 (h + h) ⊆ (powersetCard h (univ : Finset (Fin k))).image
      (fun R => R ×ˢ (univ : Finset (Fin 2))) := by
    intro S hS
    simp only [A, mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨-, hcard⟩, hrows⟩ := hS
    have hrow : ∀ r : Fin k, ((r, 0) ∈ S ↔ (r, 1) ∈ S) := by
      intro r
      have he := hrows r
      have hf : S.filter (fun p => p.1 = r) =
          ({(r, 0), (r, 1)} : Finset (Fin k × Fin 2)).filter (· ∈ S) := by
        ext ⟨r', c⟩
        simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hm, rfl⟩
          refine ⟨?_, hm⟩
          fin_cases c <;> simp
        · rintro ⟨hc, hm⟩
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hm, rfl⟩
      rw [hf, Finset.filter_insert, Finset.filter_singleton] at he
      by_cases h0 : (r, (0 : Fin 2)) ∈ S <;> by_cases h1 : (r, (1 : Fin 2)) ∈ S <;>
        simp_all
    set R := (univ : Finset (Fin k)).filter (fun r => (r, (0 : Fin 2)) ∈ S) with hR
    have hS : S = R ×ˢ (univ : Finset (Fin 2)) := by
      ext ⟨r, c⟩
      fin_cases c
      · simp [hR]
      · simp [hR, hrow r]
    refine Finset.mem_image.2 ⟨R, ?_, hS.symm⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have := congrArg Finset.card hS
    rw [Finset.card_product, hcard] at this
    simp at this
    omega
  calc (A k 2 (h + h)).card
      ≤ ((powersetCard h (univ : Finset (Fin k))).image
          (fun R => R ×ˢ (univ : Finset (Fin 2)))).card := Finset.card_le_card hsub
    _ ≤ (powersetCard h (univ : Finset (Fin k))).card := Finset.card_image_le
    _ = k.choose h := by simp [Finset.card_powersetCard]

end A7MO418507

open A7MO418507 in
theorem OMA.solution : OMA.R_mo_418507_R1.H1 := by
  intro k i hk hi hik
  obtain ⟨h, rfl⟩ := hi
  have hA := A_upper k h
  rcases Nat.even_or_odd h with he | ho
  · have hB := B_lower k h h he he
    have hpos : 1 ≤ k.choose h := Nat.choose_pos (by omega)
    calc _ ≤ k.choose h := hA
      _ ≤ k.choose h * k.choose h := Nat.le_mul_of_pos_left _ hpos
      _ ≤ _ := hB
  · obtain ⟨g, rfl⟩ := ho
    have hB := B_lower k (2 * g) (2 * g + 2) (even_two_mul g) ⟨g + 1, by ring⟩
    rw [show 2 * g + (2 * g + 2) = (2 * g + 1) + (2 * g + 1) by ring] at hB
    have hpos : 1 ≤ k.choose (2 * g) := Nat.choose_pos (by omega)
    have hsucc := Nat.choose_succ_right_eq k (2 * g + 1)
    have hmono : k.choose (2 * g + 1) ≤ k.choose (2 * g + 2) := by
      have h1 : 2 * g + 2 ≤ k - (2 * g + 1) := by omega
      have h2 : k.choose (2 * g + 1) * (2 * g + 2) ≤ k.choose (2 * g + 2) * (2 * g + 2) := by
        rw [hsucc]
        exact Nat.mul_le_mul_left _ h1
      exact Nat.le_of_mul_le_mul_right h2 (by omega)
    calc _ ≤ k.choose (2 * g + 1) := hA
      _ ≤ k.choose (2 * g + 2) := hmono
      _ ≤ k.choose (2 * g) * k.choose (2 * g + 2) := Nat.le_mul_of_pos_left _ hpos
      _ ≤ _ := hB
