import OMAReductions.R_Erdos101_erdos_101_R21_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R21.H2.R4.H2
-- Two points with distinct abscissas determine slope and intercept, so distinct four-point lines
-- share at most one point. Star cap: the lines through u give disjoint 3-sets inside P minus u.
-- Steiner bound: the lines give disjoint 12-element sets of ordered pairs inside P.offDiag.
-- Cube sum: (u, w, v1, v2, v3) maps injectively into the sigma set over P.offDiag of F(u,w)^3.

namespace A9Erdos101R21

open Finset

lemma uniq (P L₄ : Finset (ℝ × ℝ)) (hinj : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1) :
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ∀ l1 ∈ L₄, ∀ l2 ∈ L₄,
        u.2 = l1.1 * u.1 + l1.2 → v.2 = l1.1 * v.1 + l1.2 →
        u.2 = l2.1 * u.1 + l2.2 → v.2 = l2.1 * v.1 + l2.2 → l1 = l2 := by
  intro u hu v hv huv l1 _ l2 _ h1 h2 h3 h4
  have hx : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr (hinj u hu v hv huv)
  have hm : l1.1 = l2.1 := by
    have : l1.1 * (u.1 - v.1) = l2.1 * (u.1 - v.1) := by linear_combination h2 - h1 + h3 - h4
    exact mul_right_cancel₀ hx this
  have hb : l1.2 = l2.2 := by
    rw [hm] at h1
    linarith
  exact Prod.ext hm hb

end A9Erdos101R21

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R4.H2 := by
  intro P L₄ hinj hcard
  have hU := A9Erdos101R21.uniq P L₄ hinj
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    set D := L₄.filter (fun l => u.2 = l.1 * u.1 + l.2) with hD
    let A : ℝ × ℝ → Finset (ℝ × ℝ) := fun l => (P.filter (fun w => w.2 = l.1 * w.1 + l.2)).erase u
    have hA3 : ∀ l ∈ D, (A l).card = 3 := by
      intro l hl
      rw [Finset.mem_filter] at hl
      have hmem : u ∈ P.filter (fun w => w.2 = l.1 * w.1 + l.2) := Finset.mem_filter.2 ⟨hu, hl.2⟩
      have := Finset.card_erase_of_mem hmem
      rw [hcard l hl.1] at this
      simpa [A] using this
    have hdisj : (D : Set (ℝ × ℝ)).PairwiseDisjoint A := by
      intro l1 hl1 l2 hl2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      simp only [A, Finset.mem_erase, Finset.mem_filter] at hv1 hv2
      have hl1' := Finset.mem_filter.1 (Finset.mem_coe.1 hl1)
      have hl2' := Finset.mem_filter.1 (Finset.mem_coe.1 hl2)
      exact hne (hU u hu v hv1.2.1 (Ne.symm hv1.1) l1 hl1'.1 l2 hl2'.1 hl1'.2 hv1.2.2 hl2'.2 hv2.2.2)
    have hsub : D.biUnion A ⊆ P.erase u := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨l, _, hv⟩ := hv
      simp only [A, Finset.mem_erase, Finset.mem_filter] at hv
      exact Finset.mem_erase.2 ⟨hv.1, hv.2.1⟩
    have h1 : (D.biUnion A).card = ∑ l ∈ D, (A l).card := Finset.card_biUnion hdisj
    have h2 : ∑ l ∈ D, (A l).card = ∑ _l ∈ D, 3 := Finset.sum_congr rfl hA3
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at h3
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  · let B : ℝ × ℝ → Finset ((ℝ × ℝ) × (ℝ × ℝ)) := fun l =>
      (P.filter (fun w => w.2 = l.1 * w.1 + l.2)).offDiag
    have hB : ∀ l ∈ L₄, (B l).card = 12 := by
      intro l hl
      simp only [B]
      rw [Finset.offDiag_card, hcard l hl]
    have hdisj : (L₄ : Set (ℝ × ℝ)).PairwiseDisjoint B := by
      intro l1 hl1 l2 hl2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [B, Finset.mem_offDiag, Finset.mem_filter] at hx1 hx2
      exact hne (hU x.1 hx1.1.1 x.2 hx1.2.1.1 hx1.2.2 l1 hl1 l2 hl2 hx1.1.2 hx1.2.1.2 hx2.1.2
        hx2.2.1.2)
    have hsub : L₄.biUnion B ⊆ P.offDiag := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨l, _, hx⟩ := hx
      simp only [B, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
    have h1 : (L₄.biUnion B).card = ∑ l ∈ L₄, (B l).card := Finset.card_biUnion hdisj
    have h2 : ∑ l ∈ L₄, (B l).card = ∑ _l ∈ L₄, 12 := Finset.sum_congr rfl hB
    have h3 := Finset.card_le_card hsub
    rw [Finset.offDiag_card] at h3
    rw [Finset.sum_const, smul_eq_mul] at h2
    rw [Nat.mul_sub_one]
    omega
  · let F : (ℝ × ℝ) × (ℝ × ℝ) → Finset (ℝ × ℝ) := fun uw =>
      P.filter (fun v =>
        uw.1 ≠ v ∧ v ≠ uw.2 ∧
        ∃ l ∈ L₄, ∃ r ∈ L₄, l.1 ≠ r.1 ∧
          uw.1.2 = l.1 * uw.1.1 + l.2 ∧ v.2 = l.1 * v.1 + l.2 ∧
          v.2 = r.1 * v.1 + r.2 ∧ uw.2.2 = r.1 * uw.2.1 + r.2)
    have hR : ∑ uw ∈ P.offDiag, (F uw).card ^ 3 =
        ((P.offDiag).sigma (fun uw => F uw ×ˢ F uw ×ˢ F uw)).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro uw _
      rw [Finset.card_product, Finset.card_product]
      ring
    refine le_trans ?_ (le_of_eq hR.symm)
    apply Finset.card_le_card_of_injOn (fun q => (⟨(q.1, q.2.1), (q.2.2.1, q.2.2.2.1, q.2.2.2.2)⟩ :
      Σ _ : (ℝ × ℝ) × (ℝ × ℝ), (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    · intro q hq
      obtain ⟨u, w, v1, v2, v3⟩ := q
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hq
      obtain ⟨⟨hu, hw, hv1, hv2, hv3⟩, huw, _, _, _, hall⟩ := hq
      have g1 := hall v1 (by simp)
      have g2 := hall v2 (by simp)
      have g3 := hall v3 (by simp)
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag,
        Finset.mem_product, F, Finset.mem_filter]
      exact ⟨⟨hu, hw, huw⟩, ⟨hv1, g1⟩, ⟨hv2, g2⟩, ⟨hv3, g3⟩⟩
    · intro q1 _ q2 _ h
      obtain ⟨u, w, v1, v2, v3⟩ := q1
      obtain ⟨u', w', v1', v2', v3'⟩ := q2
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
      rfl
