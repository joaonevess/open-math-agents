import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1
import Mathlib

open EuclideanGeometry Filter

namespace A9Erdos102

theorem line_eq {L₁ L₂ : AffineSubspace ℝ ℝ²} (h₁ : IsLine L₁) (h₂ : IsLine L₂) {p q : ℝ²}
    (hpq : p ≠ q) (hp₁ : p ∈ L₁) (hq₁ : q ∈ L₁) (hp₂ : p ∈ L₂) (hq₂ : q ∈ L₂) : L₁ = L₂ := by
  have hdir : ∀ L : AffineSubspace ℝ ℝ², IsLine L → p ∈ L → q ∈ L →
      L.direction = ℝ ∙ (p -ᵥ q) := by
    intro L hL hp hq
    have hle : (line[ℝ, p, q]).direction ≤ L.direction :=
      AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
    rw [direction_affineSpan, vectorSpan_pair] at hle
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_singleton (vsub_ne_zero.mpr hpq)]
    exact hL.symm
  apply AffineSubspace.ext_of_direction_eq
  · rw [hdir L₁ h₁ hp₁ hq₁, hdir L₂ h₂ hp₂ hq₂]
  · exact ⟨p, hp₁, hp₂⟩

def R (Q : Finset ℝ²) : Set (AffineSubspace ℝ ℝ²) := {L | IsLine L ∧ 3 < Erdos102.pointsOn Q L}

def D (Q : Finset ℝ²) (q : ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  {L | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}

theorem pair_exists {Q : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (h : 3 < Erdos102.pointsOn Q L) :
    ∃ pq : ℝ² × ℝ², pq.1 ∈ Q ∧ pq.2 ∈ Q ∧ pq.1 ≠ pq.2 ∧ pq.1 ∈ L ∧ pq.2 ∈ L := by
  classical
  unfold Erdos102.pointsOn at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_trans (by norm_num : 1 < 3) h)
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  exact ⟨(a, b), ha'.1, hb'.1, hab, ha'.2, hb'.2⟩

theorem rich_bound (Q : Finset ℝ²) : (R Q).Finite ∧ (R Q).ncard ≤ Q.card ^ 2 := by
  classical
  let g : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : ∃ pq : ℝ² × ℝ², pq.1 ∈ Q ∧ pq.2 ∈ Q ∧ pq.1 ≠ pq.2 ∧ pq.1 ∈ L ∧ pq.2 ∈ L
    then h.choose else 0
  have hg : ∀ L ∈ R Q, (g L).1 ∈ Q ∧ (g L).2 ∈ Q ∧ (g L).1 ≠ (g L).2 ∧ (g L).1 ∈ L ∧
      (g L).2 ∈ L := by
    intro L hL
    have h := pair_exists hL.2
    simp only [g, dif_pos h]
    exact h.choose_spec
  have hinj : Set.InjOn g (R Q) := by
    intro L₁ h₁ L₂ h₂ heq
    obtain ⟨-, -, -, d1, e1⟩ := hg L₁ h₁
    obtain ⟨-, -, c2, d2, e2⟩ := hg L₂ h₂
    rw [heq] at d1 e1
    exact line_eq h₁.1 h₂.1 c2 d1 e1 d2 e2
  have hmaps : ∀ L ∈ R Q, g L ∈ ((Q ×ˢ Q : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²)) := by
    intro L hL
    obtain ⟨a, b, -⟩ := hg L hL
    rw [Finset.mem_coe, Finset.mem_product]
    exact ⟨a, b⟩
  refine ⟨Set.Finite.of_finite_image ((Q ×ˢ Q).finite_toSet.subset
    (Set.image_subset_iff.mpr hmaps)) hinj, ?_⟩
  have := Set.ncard_le_ncard_of_injOn g hmaps hinj
  rw [Set.ncard_coe_finset, Finset.card_product] at this
  rw [sq]
  exact this

theorem delete (Q : Finset ℝ²) (q : ℝ²) :
    (R Q).ncard ≤ (R (Q.erase q)).ncard + (D Q q).ncard := by
  classical
  have hsub : R Q ⊆ R (Q.erase q) ∪ D Q q := by
    rintro L ⟨hL, h3⟩
    by_cases hq : q ∈ L
    · exact Or.inr ⟨hL, hq, h3⟩
    · refine Or.inl ⟨hL, ?_⟩
      have : Erdos102.pointsOn (Q.erase q) L = Erdos102.pointsOn Q L := by
        unfold Erdos102.pointsOn
        rw [Finset.filter_erase, Finset.erase_eq_self.mpr]
        rw [Finset.mem_filter]
        exact fun h => hq h.2
      rw [this]
      exact h3
  have hfin : (R (Q.erase q) ∪ D Q q).Finite :=
    (rich_bound (Q.erase q)).1.union ((rich_bound Q).1.subset (fun L hL => ⟨hL.1, hL.2.2⟩))
  exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)

theorem prune (c : ℝ) (hc : 0 < c) (P : Finset ℝ²) : ∀ k : ℕ, ∀ Q ⊆ P, Q.card = k →
    c * (P.card : ℝ) ^ 2 / 2 + k * (c * P.card / 2) ≤ ((R Q).ncard : ℝ) →
    ∃ Q' ⊆ P, c / 2 * (P.card : ℝ) ^ 2 ≤ ((R Q').ncard : ℝ) ∧
      c / 2 * (P.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) ^ 2 ∧
      ∀ q ∈ Q', c / 2 * (P.card : ℝ) ≤ ((D Q' q).ncard : ℝ) := by
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  intro k
  induction k with
  | zero =>
    intro Q hQ hk hinv
    refine ⟨Q, hQ, by push_cast at hinv; linarith, ?_, ?_⟩
    · have h2 : ((R Q).ncard : ℝ) ≤ (Q.card : ℝ) ^ 2 := by exact_mod_cast (rich_bound Q).2
      push_cast at hinv
      linarith
    · intro q hq
      rw [Finset.card_eq_zero] at hk
      rw [hk] at hq
      exact absurd hq (Finset.notMem_empty q)
  | succ k ih =>
    intro Q hQ hk hinv
    by_cases hall : ∀ q ∈ Q, c / 2 * (P.card : ℝ) ≤ ((D Q q).ncard : ℝ)
    · have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (c * P.card / 2) := by positivity
      have h2 : ((R Q).ncard : ℝ) ≤ (Q.card : ℝ) ^ 2 := by exact_mod_cast (rich_bound Q).2
      refine ⟨Q, hQ, by linarith, by linarith, hall⟩
    · push_neg at hall
      obtain ⟨q, hq, hlt⟩ := hall
      apply ih (Q.erase q) ((Finset.erase_subset q Q).trans hQ)
        (by rw [Finset.card_erase_of_mem hq, hk]; rfl)
      have hdel : ((R Q).ncard : ℝ) ≤ ((R (Q.erase q)).ncard : ℝ) + ((D Q q).ncard : ℝ) := by
        exact_mod_cast delete Q q
      push_cast at hinv
      linarith

end A9Erdos102

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1.H2 := by
  intro c hc P hrich
  exact A9Erdos102.prune c hc P P.card P subset_rfl rfl (by
    have : c * (P.card : ℝ) ^ 2 / 2 + (P.card : ℝ) * (c * P.card / 2) = c * (P.card : ℝ) ^ 2 := by
      ring
    rw [this]
    exact hrich)
