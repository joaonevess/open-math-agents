import OMAReductions.R_Erdos101_erdos_101_R33

namespace A7E101

open EuclideanGeometry

lemma ext2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma line_mem (p q x : ℝ²) (hpq : p ≠ q) :
    x ∈ line[ℝ, p, q] ↔ -(q 1 - p 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hcoord : ∀ (r : ℝ) (i : Fin 2), (AffineMap.lineMap p q r : ℝ²) i = p i + r * (q i - p i) := by
    intro r i
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    ring
  constructor
  · rintro ⟨r, rfl⟩
    rw [hcoord, hcoord]
    ring
  · intro h
    by_cases h0 : q 0 = p 0
    · have h1 : q 1 ≠ p 1 := by
        intro h1
        exact hpq (ext2 h0.symm h1.symm)
      have h1' : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1
      refine ⟨(x 1 - p 1) / (q 1 - p 1), ext2 ?_ ?_⟩
      · rw [hcoord, h0, sub_self, mul_zero, add_zero]
        rw [h0, sub_self, zero_mul, add_zero] at h
        have := mul_eq_zero.mp h
        rcases this with h2 | h2
        · exact absurd (neg_eq_zero.mp h2) h1'
        · linarith
      · rw [hcoord]
        field_simp
        ring
    · have h0' : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
      refine ⟨(x 0 - p 0) / (q 0 - p 0), ext2 ?_ ?_⟩
      · rw [hcoord]
        field_simp
        ring
      · rw [hcoord]
        field_simp
        linarith

lemma exists_pair (S : Set ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor 4 S) :
    ∃ pq : ℝ² × ℝ², pq.1 ≠ pq.2 ∧ L = line[ℝ, pq.1, pq.2] := by
  obtain ⟨⟨p, _, q, _, hpq, h⟩, _⟩ := hL
  exact ⟨(p, q), hpq, h.symm⟩

lemma exists_third (S : Finset ℝ²) (hS : 5 ≤ S.card) (hnc : NonCollinearFor 5 (S : Set ℝ²)) :
    ∃ v₀ ∈ S, ∃ v₁ ∈ S, ∃ v₂ ∈ S, v₀ ≠ v₁ ∧
      (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0) ≠ 0 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  by_contra hcon
  push Not at hcon
  have hall : ∀ r ∈ S, r ∈ line[ℝ, p, q] := by
    intro r hr
    rw [line_mem p q r hpq]
    have := hcon p hp q hq r hr hpq
    linarith
  obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq hS
  apply hnc (A : Set ℝ²) (by exact_mod_cast hAS) A.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hAc)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q -ᵥ p, fun x hx => ?_⟩
  have hxl := hall x (hAS hx)
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hxl
  obtain ⟨r, hr⟩ := hxl
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

end A7E101

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R33.H1 := by
  intro S B hS hnc hB
  classical
  obtain ⟨v₀, h0S, v₁, h1S, v₂, h2S, h01, hD⟩ := A7E101.exists_third S hS hnc
  set D := (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0) with hDdef
  have h02 : v₀ ≠ v₂ := by
    rintro rfl
    apply hD
    ring
  have h12 : v₁ ≠ v₂ := by
    rintro rfl
    apply hD
    ring
  let w₁ : ℝ² → ℝ := fun p => ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / D
  let w₂ : ℝ² → ℝ := fun p => ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / D
  let w₀ : ℝ² → ℝ := fun p => 1 - w₁ p - w₂ p
  have hrep : ∀ p : ℝ², w₀ p + w₁ p + w₂ p = 1 ∧
      w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 = p 0 ∧
      w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 = p 1 := by
    intro p
    refine ⟨by simp only [w₀]; ring, ?_, ?_⟩
    · simp only [w₀, w₁, w₂]
      field_simp
      ring
    · simp only [w₀, w₁, w₂]
      field_simp
      ring
  let pr : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : ∃ pq : ℝ² × ℝ², pq.1 ≠ pq.2 ∧ L = line[ℝ, pq.1, pq.2] then Classical.choose h else (0, 0)
  let ℓ : AffineSubspace ℝ ℝ² → ℝ² → ℝ := fun L x =>
    -((pr L).2 1 - (pr L).1 1) * (x 0 - (pr L).1 0) + ((pr L).2 0 - (pr L).1 0) * (x 1 - (pr L).1 1)
  let β : AffineSubspace ℝ ℝ² → ℝ := fun L => ℓ L v₁ / ℓ L v₀
  let γ : AffineSubspace ℝ ℝ² → ℝ := fun L => ℓ L v₂ / ℓ L v₀
  refine ⟨v₀, v₁, v₂, w₀, w₁, w₂, _, β, γ, h0S, h1S, h2S, h01, h02, h12, hrep,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [w₀, w₁, w₂]; field_simp; ring
  · simp only [w₁]; field_simp; ring
  · simp only [w₂]; field_simp; ring
  · simp only [w₀, w₁, w₂]; field_simp; ring
  · simp only [w₁]; rw [div_eq_one_iff_eq hD, hDdef]
  · simp only [w₂]; field_simp; ring
  · simp only [w₀, w₁, w₂]; field_simp; ring
  · simp only [w₁]; field_simp; ring
  · simp only [w₂]; field_simp; ring
  · intro L hL
    obtain ⟨hLB, hv0, hv1, hv2⟩ := Finset.mem_filter.mp hL
    have hex := A7E101.exists_pair _ L (hB L hLB)
    have hpr : pr L = Classical.choose hex := dif_pos hex
    have hspec := Classical.choose_spec hex
    rw [← hpr] at hspec
    obtain ⟨hne, hLeq⟩ := hspec
    have hmem : ∀ x : ℝ², x ∈ L ↔ ℓ L x = 0 := by
      intro x
      have h1 := A7E101.line_mem _ _ x hne
      rw [← hLeq] at h1
      exact h1
    have hl0 : ℓ L v₀ ≠ 0 := fun h => hv0 ((hmem v₀).mpr h)
    have hl1 : ℓ L v₁ ≠ 0 := fun h => hv1 ((hmem v₁).mpr h)
    have hl2 : ℓ L v₂ ≠ 0 := fun h => hv2 ((hmem v₂).mpr h)
    refine ⟨div_ne_zero hl1 hl0, div_ne_zero hl2 hl0, fun x => ?_⟩
    obtain ⟨hs, hx0, hx1⟩ := hrep x
    have hdec : ℓ L x = w₀ x * ℓ L v₀ + w₁ x * ℓ L v₁ + w₂ x * ℓ L v₂ := by
      simp only [ℓ]
      linear_combination ((pr L).2 1 - (pr L).1 1) * hx0 - ((pr L).2 0 - (pr L).1 0) * hx1 +
        (-((pr L).2 1 - (pr L).1 1) * (pr L).1 0 + ((pr L).2 0 - (pr L).1 0) * (pr L).1 1) * hs
    have hkey : ℓ L x = ℓ L v₀ * (w₀ x + β L * w₁ x + γ L * w₂ x) := by
      rw [hdec]
      simp only [β, γ]
      field_simp
    rw [hmem, hkey, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hl0
      · exact h
    · intro h
      exact Or.inr h
