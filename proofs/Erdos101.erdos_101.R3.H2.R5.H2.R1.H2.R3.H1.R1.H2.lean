import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1
import Mathlib

namespace A9E101C

open EuclideanGeometry Finset
open scoped Classical


theorem collinear_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

theorem on_line_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hTS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx => (Finset.mem_filter.mp (hTsub hx)).1
  have hTcol : Collinear ℝ (T : Set ℝ²) :=
    collinear_of_subset_line fun x hx => (Finset.mem_filter.mp (hTsub hx)).2
  exact hnc (T : Set ℝ²) hTS T.finite_toSet (by rw [Set.ncard_coe_finset]; exact hTcard) hTcol

theorem piece_le_two {U : Finset ℝ²} {P : Fin 4 → Finset ℝ²} (hd : ∀ i, Disjoint U (P i))
    (hnc : NonCollinearFor 5 ((U ∪ univ.biUnion P : Finset ℝ²) : Set ℝ²))
    {i : Fin 4} {a b : ℝ²} (ha : a ∈ P i) (hb : b ∈ P i) (hab : a ≠ b) :
    (U.filter (fun q => q ∈ line[ℝ, a, b])).card ≤ 2 := by
  have haU : a ∉ U := fun h => Finset.disjoint_left.mp (hd i) h ha
  have hbU : b ∉ U := fun h => Finset.disjoint_left.mp (hd i) h hb
  have hsub : U.filter (fun q => q ∈ line[ℝ, a, b]) ∪ {a, b} ⊆
      (U ∪ univ.biUnion P).filter (fun q => q ∈ line[ℝ, a, b]) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with hx | rfl | rfl
    · rw [Finset.mem_filter] at hx
      exact ⟨Finset.mem_union_left _ hx.1, hx.2⟩
    · exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩),
        left_mem_affineSpan_pair ℝ _ _⟩
    · exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hb⟩),
        right_mem_affineSpan_pair ℝ _ _⟩
  have hdisj : Disjoint (U.filter (fun q => q ∈ line[ℝ, a, b])) {a, b} := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rw [Finset.mem_insert, Finset.mem_singleton] at hx2
    have := (Finset.mem_filter.mp hx).1
    rcases hx2 with rfl | rfl
    · exact haU this
    · exact hbU this
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab] at h1
  have h2 := on_line_le_four hnc a b
  omega

theorem solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1.H2 := by
  intro U P D hd hnc
  have hcover : {q ∈ U | ∃ i, ∃ a ∈ (P i ∩ D), ∃ b ∈ P i, a ≠ b ∧ q ∈ line[ℝ, a, b]} ⊆
      univ.biUnion (fun i => (P i ∩ D).biUnion (fun a => ((P i).erase a).biUnion
        (fun b => U.filter (fun q => q ∈ line[ℝ, a, b])))) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqU, i, a, ha, b, hb, hab, hq⟩ := hq
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩,
        Finset.mem_filter.mpr ⟨hqU, hq⟩⟩⟩⟩
  refine (Finset.card_le_card hcover).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine (Finset.card_biUnion_le).trans ?_
  have hstep : ∀ a ∈ P i ∩ D, (((P i).erase a).biUnion
      (fun b => U.filter (fun q => q ∈ line[ℝ, a, b]))).card ≤ 2 * (P i).card := by
    intro a ha
    have haP : a ∈ P i := (Finset.mem_inter.mp ha).1
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ b ∈ (P i).erase a, (U.filter (fun q => q ∈ line[ℝ, a, b])).card
        ≤ ∑ b ∈ (P i).erase a, 2 := Finset.sum_le_sum (fun b hb =>
          piece_le_two hd hnc haP (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm)
      _ = 2 * ((P i).erase a).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (P i).card := Nat.mul_le_mul_left 2 (Finset.card_erase_le)
  calc ∑ a ∈ P i ∩ D, (((P i).erase a).biUnion
        (fun b => U.filter (fun q => q ∈ line[ℝ, a, b]))).card
      ≤ ∑ a ∈ P i ∩ D, 2 * (P i).card := Finset.sum_le_sum hstep
    _ = 2 * ((P i).card * (P i ∩ D).card) := by
        rw [Finset.sum_const, smul_eq_mul]
        ring

end A9E101C

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1.H2 := A9E101C.solution
