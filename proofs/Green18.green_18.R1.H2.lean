import OMAReductions.R_Green18_green_18_R1
import Mathlib

/-!
Abelian case of the naive-corners count. With `t = {(a, b, a * b) : (a, b) ∈ A}` the tripartite
graph of `t` has `|A|` edge-disjoint explicit triangles, so it is `α/9`-far from triangle-free and
Mathlib's triangle removal lemma (`FarFromTriangleFree.le_card_cliqueFinset`) gives at least
`triangleRemovalBound (α/9) * (3|G|)^3` triangles. In an abelian group every triangle
`(a, b, c)` gives the corner `(a, b, c b⁻¹ a⁻¹)`, so triangles are at most naive corners plus the
`|A|` trivial ones, which is negligible once `|G| ≥ 1/δ`.
-/

namespace A8Green18

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open SimpleGraph.TripartiteFromTriangles.Graph

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- Triangle indices `(a, b, a * b)` for `(a, b) ∈ A`. -/
def tri (A : Finset (G × G)) : Finset (G × G × G) :=
  A.map ⟨fun p => (p.1, p.2, p.1 * p.2), by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    simp [h.1, h.2.1]⟩

lemma mem_tri (A : Finset (G × G)) (a b c : G) :
    (a, b, c) ∈ tri A ↔ (a, b) ∈ A ∧ c = a * b := by
  simp only [tri, mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, h, he⟩
    change (x, y, x * y) = (a, b, c) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(a, b), h, rfl⟩

instance (A : Finset (G × G)) : ExplicitDisjoint (tri A) where
  inj₀ := by
    intro a b c a' h h'
    rw [mem_tri] at h h'
    have := h.2.symm.trans h'.2
    exact mul_right_cancel this
  inj₁ := by
    intro a b c b' h h'
    rw [mem_tri] at h h'
    exact mul_left_cancel (h.2.symm.trans h'.2)
  inj₂ := by
    intro a b c c' h h'
    rw [mem_tri] at h h'
    exact h.2.trans h'.2.symm

/-- All corners, including the trivial ones `g = 1`. -/
def S (A : Finset (G × G)) : Finset (G × G × G) :=
  (univ : Finset (G × G × G)).filter fun p =>
    (p.1, p.2.1) ∈ A ∧ (p.2.2 * p.1, p.2.1) ∈ A ∧ (p.1, p.2.2 * p.2.1) ∈ A

lemma card_cliques_le (A : Finset (G × G)) (hcomm : ∀ a b : G, a * b = b * a) :
    #((graph (tri A)).cliqueFinset 3) ≤ #(S A) := by
  have hsub : (graph (tri A)).cliqueFinset 3 ⊆
      (S A).image (fun p => toTriangle (p.1, p.2.1, p.2.2 * p.1 * p.2.1)) := by
    intro s hs
    rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs
    obtain ⟨a, b, c, habc, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
    obtain ⟨c', hc'⟩ := in₀₁_iff.1 hab
    obtain ⟨b', hb'⟩ := in₀₂_iff.1 hac
    obtain ⟨a', ha'⟩ := in₁₂_iff.1 hbc
    rw [mem_tri] at hc' hb' ha'
    rw [mem_image]
    refine ⟨(a, b, c * b⁻¹ * a⁻¹), ?_, ?_⟩
    · simp only [S, mem_filter, mem_univ, true_and]
      refine ⟨hc'.1, ?_, ?_⟩
      · have : c * b⁻¹ * a⁻¹ * a = a' := by
          rw [ha'.2]
          group
        rw [this]
        exact ha'.1
      · have : c * b⁻¹ * a⁻¹ * b = b' := by
          rw [hb'.2]
          calc a * b' * b⁻¹ * a⁻¹ * b = a * b' * (b⁻¹ * a⁻¹) * b := by group
            _ = a * b' * (a⁻¹ * b⁻¹) * b := by rw [hcomm b⁻¹ a⁻¹]
            _ = a * (b' * a⁻¹) := by group
            _ = a * (a⁻¹ * b') := by rw [hcomm b' a⁻¹]
            _ = b' := by group
        rw [this]
        exact hb'.1
    · rw [← habc]
      simp only [toTriangle_apply]
      congr 3
      group
  calc #((graph (tri A)).cliqueFinset 3)
      ≤ #((S A).image (fun p => toTriangle (p.1, p.2.1, p.2.2 * p.1 * p.2.1))) := card_le_card hsub
    _ ≤ #(S A) := card_image_le

lemma card_S_le (A : Finset (G × G)) : #(S A) ≤ Green18.numNaiveCorners A + #A := by
  rw [← card_filter_add_card_filter_not (s := S A) (fun p => p.2.2 ≠ 1)]
  gcongr
  · apply le_of_eq
    unfold Green18.numNaiveCorners
    congr 1
    ext ⟨x, y, g⟩
    simp only [S, mem_filter, mem_univ, true_and]
    tauto
  · apply card_le_card_of_injOn (fun p => (p.1, p.2.1))
    · intro p hp
      simp only [S, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hp
      exact hp.1.1
    · rintro ⟨x, y, g⟩ hp ⟨x', y', g'⟩ hp' h
      simp only [S, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq, not_not] at hp hp'
      simp only [Prod.mk.injEq] at h
      rw [hp.2, hp'.2, h.1, h.2]

theorem sol : ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
      (∀ a b : G, a * b = b * a) →
      Fintype.card G ≥ m₀ →
      (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
      (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3 := by
  intro α hα
  set δ := triangleRemovalBound (α / 9) with hδ
  have hδpos : 0 < δ := triangleRemovalBound_pos (by positivity)
  refine ⟨δ, hδpos, ⌈δ⁻¹⌉₊, ?_⟩
  intro G _ _ _ A hcomm hm hA
  have hfar : (graph (tri A)).FarFromTriangleFree (α / 9) := by
    apply farFromTriangleFree
    rw [tri, card_map]
    push_cast
    nlinarith [hA]
  have h1 := hfar.le_card_cliqueFinset
  have h2 := card_cliques_le A hcomm
  have h3 := card_S_le A
  have hAle : (#A : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by
    have := card_le_univ A
    rw [Fintype.card_prod] at this
    exact_mod_cast (by nlinarith [this] : #A ≤ Fintype.card G ^ 2)
  rw [Fintype.card_sum, Fintype.card_sum] at h1
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hN1 : δ⁻¹ ≤ N := by
    have := Nat.le_ceil δ⁻¹
    exact this.trans (by rw [hN]; exact_mod_cast hm)
  have hδN : 1 ≤ δ * N := by
    have := mul_le_mul_of_nonneg_left hN1 hδpos.le
    rwa [mul_inv_cancel₀ hδpos.ne'] at this
  have hN0 : 0 ≤ N := by positivity
  have hK : δ * (N + N + N) ^ 3 ≤ (Green18.numNaiveCorners A : ℝ) + #A := by
    have : (#((graph (tri A)).cliqueFinset 3) : ℝ) ≤ Green18.numNaiveCorners A + #A := by
      exact_mod_cast h2.trans h3
    push_cast at h1
    linarith
  have hsq : N ^ 2 ≤ δ * N ^ 3 := by
    have : N ^ 2 * 1 ≤ N ^ 2 * (δ * N) := mul_le_mul_of_nonneg_left hδN (by positivity)
    nlinarith
  nlinarith [hK, hAle, hsq, hδpos, hN0]

end A8Green18

theorem OMA.solution : OMA.R_Green18_green_18_R1.H2 := A8Green18.sol
