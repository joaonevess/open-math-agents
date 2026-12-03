import OMAStatements.S_mse_391917
import Mathlib.FieldTheory.PrimitiveElement

namespace A5Aux

open IntermediateField

theorem steinitz {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (IntermediateField k F)) (hS : ∀ M, M ∈ S ↔ M ≠ ⊤)
    (C : Finset k) (hC : S.card < C.card) :
    ∀ (r : ℕ) (g : Fin (r + 1) → F), ∃ c : Fin (r + 1) → k, c 0 = 1 ∧
      (∀ i : Fin (r + 1), i ≠ 0 → c i ∈ C) ∧
      adjoin k {∑ i : Fin (r + 1), algebraMap k F (c i) * g i} = adjoin k (Set.range g) := by
  intro r
  induction r with
  | zero =>
    intro g
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨fun _ => 1, rfl, fun i hi => absurd (Subsingleton.elim i 0) hi, ?_⟩
    have hr : Set.range g = {g 0} := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        simp [Subsingleton.elim i 0]
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hr]
    simp
  | succ r ih =>
    intro g
    obtain ⟨c', hc'0, hc'C, hβ⟩ := ih (fun i => g (Fin.castSucc i))
    set β : F := ∑ i : Fin (r + 1), algebraMap k F (c' i) * g (Fin.castSucc i) with hβdef
    set x : F := g (Fin.last (r + 1)) with hxdef
    set M := adjoin k (Set.range g) with hM
    have hgM : ∀ i, g i ∈ M := fun i => subset_adjoin k _ ⟨i, rfl⟩
    have hβM : β ∈ M :=
      sum_mem (fun i _ => M.mul_mem (M.algebraMap_mem _) (hgM _))
    have hxM : x ∈ M := hgM _
    have hγM : ∀ c : k, β + algebraMap k F c * x ∈ M :=
      fun c => M.add_mem hβM (M.mul_mem (M.algebraMap_mem _) hxM)
    have hex : ∃ c ∈ C, adjoin k {β + algebraMap k F c * x} = M := by
      by_contra hcon
      simp only [not_exists, not_and] at hcon
      have hmaps : ∀ c ∈ C, adjoin k {β + algebraMap k F c * x} ∈ S := by
        intro c hc
        rw [hS]
        intro htop
        have hle : adjoin k {β + algebraMap k F c * x} ≤ M := (adjoin_simple_le_iff).mpr (hγM c)
        rw [htop] at hle
        have hMtop : M = ⊤ := top_le_iff.mp hle
        exact hcon c hc (htop.trans hMtop.symm)
      obtain ⟨c1, hc1, c2, hc2, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hC hmaps
      set N := adjoin k {β + algebraMap k F c1 * x} with hN
      have h1 : β + algebraMap k F c1 * x ∈ N := mem_adjoin_simple_self k _
      have h2 : β + algebraMap k F c2 * x ∈ N := by
        have : β + algebraMap k F c2 * x ∈ adjoin k {β + algebraMap k F c2 * x} :=
          mem_adjoin_simple_self k _
        rw [← heq] at this
        exact this
      have hd : algebraMap k F (c1 - c2) ≠ 0 :=
        (map_ne_zero (algebraMap k F)).mpr (sub_ne_zero.mpr hne)
      have hxN : x ∈ N := by
        have : x = (algebraMap k F (c1 - c2))⁻¹ *
            ((β + algebraMap k F c1 * x) - (β + algebraMap k F c2 * x)) := by
          rw [map_sub]
          have : (β + algebraMap k F c1 * x) - (β + algebraMap k F c2 * x) =
              (algebraMap k F c1 - algebraMap k F c2) * x := by ring
          rw [this, ← map_sub]
          rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        rw [this]
        exact N.mul_mem (N.inv_mem (N.algebraMap_mem _)) (N.sub_mem h1 h2)
      have hβN : β ∈ N := by
        have : β = (β + algebraMap k F c1 * x) - algebraMap k F c1 * x := by ring
        rw [this]
        exact N.sub_mem h1 (N.mul_mem (N.algebraMap_mem _) hxN)
      have hMN : M ≤ N := by
        rw [hM, adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last => exact hxN
        | cast j =>
          have : g (Fin.castSucc j) ∈ adjoin k (Set.range fun i => g (Fin.castSucc i)) :=
            subset_adjoin k _ ⟨j, rfl⟩
          rw [← hβ] at this
          exact (adjoin_simple_le_iff.mpr hβN) this
      have hNM : N ≤ M := (adjoin_simple_le_iff).mpr (hγM c1)
      exact hcon c1 hc1 (le_antisymm hNM hMN)
    obtain ⟨c, hcC, hcM⟩ := hex
    refine ⟨Fin.snoc (α := fun _ => k) c' c, ?_, ?_, ?_⟩
    · have : (0 : Fin (r + 1 + 1)) = Fin.castSucc (0 : Fin (r + 1)) := rfl
      rw [this, Fin.snoc_castSucc]
      exact hc'0
    · intro i
      induction i using Fin.lastCases with
      | last => intro _; simpa using hcC
      | cast j =>
        intro hj
        have hj' : j ≠ 0 := fun h => hj (by rw [h]; rfl)
        simpa using hc'C j hj'
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hcM

end A5Aux

theorem OMA.solution : type_of% @OMA.S_mse_391917.main := by
  intro k F _ _ _ S hS
  refine ⟨?_, ?_⟩
  · intro C hC r g hg
    obtain ⟨c, hc0, hcC, hcad⟩ := A5Aux.steinitz S hS C hC r g
    exact ⟨c, hc0, hcC, hcad.trans hg⟩
  · intro hk hF
    have hFin : Finite F := Module.finite_of_finite k
    refine ⟨hFin, ?_⟩
    obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top k F
    refine ⟨α, fun M hM hαM => ?_, hα⟩
    have hle : IntermediateField.adjoin k {α} ≤ M := IntermediateField.adjoin_simple_le_iff.mpr hαM
    rw [hα] at hle
    exact ((hS M).mp hM) (top_le_iff.mp hle)

