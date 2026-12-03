import OMAStatements.S_mo_254753

namespace ZetaAux
open OMA.S_mo_254753 Finset

open Classical in
lemma avoid_eq {n : ℕ} (H : Graph n) (j : ℕ) (ws : List (Graph n)) :
    ∀ F : Graph n, avoid H j F ws =
      ((((H \ F).powersetCard j).filter (fun G => ∀ W ∈ ws, ¬ Disjoint G W)).card : ℤ) := by
  induction ws with
  | nil =>
    intro F
    simp [avoid, Finset.card_powersetCard]
  | cons W ws ih =>
    intro F
    rw [avoid, ih, ih]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := ((H \ F).powersetCard j).filter (fun G => ∀ W ∈ ws, ¬ Disjoint G W))
      (fun G => Disjoint G W)
    have hB : ((H \ (F ∪ W)).powersetCard j).filter (fun G => ∀ W' ∈ ws, ¬ Disjoint G W') =
        (((H \ F).powersetCard j).filter (fun G => ∀ W ∈ ws, ¬ Disjoint G W)).filter
          (fun G => Disjoint G W) := by
      ext G
      simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_union_right]
      tauto
    have hC : ((H \ F).powersetCard j).filter (fun G => ∀ W' ∈ W :: ws, ¬ Disjoint G W') =
        (((H \ F).powersetCard j).filter (fun G => ∀ W ∈ ws, ¬ Disjoint G W)).filter
          (fun G => ¬ Disjoint G W) := by
      ext G
      simp only [mem_filter, List.forall_mem_cons]
      tauto
    rw [hB, hC]
    omega

lemma cut_sub {n : ℕ} (H G : Graph n) (A : Finset (Fin n)) (hG : G ⊆ H) : cut G A ⊆ cut H A := by
  intro e he
  simp only [cut, mem_filter] at he ⊢
  exact ⟨hG he.1, he.2⟩

lemma mem_cut {n : ℕ} (H G : Graph n) (A : Finset (Fin n)) (hG : G ⊆ H) (e : Edge n)
    (he : e ∈ cut H A) (heG : e ∈ G) : e ∈ cut G A := by
  simp only [cut, mem_filter] at he ⊢
  exact ⟨heG, he.2⟩

lemma hit_iff {n : ℕ} (H : Graph n) (k : ℕ) (G : Graph n) (hG : G ⊆ H) :
    (∀ W ∈ (forbidden H k).toList, ¬ Disjoint G W) ↔ atLeast G k := by
  constructor
  · intro h A hA
    by_contra hlt
    replace hlt := not_le.mp hlt
    apply h (cut H A \ cut G A)
    · rw [Finset.mem_toList]
      simp only [forbidden, mem_biUnion, mem_image, mem_filter, mem_powerset]
      exact ⟨A, hA, cut G A, ⟨cut_sub H G A hG, hlt⟩, rfl⟩
    · rw [Finset.disjoint_left]
      intro e heG heW
      rw [mem_sdiff] at heW
      exact heW.2 (mem_cut H G A hG e heW.1 heG)
  · intro hat W hW hdisj
    rw [Finset.mem_toList] at hW
    simp only [forbidden, mem_biUnion, mem_image, mem_filter, mem_powerset] at hW
    obtain ⟨A, hA, B, ⟨hBsub, hBlt⟩, rfl⟩ := hW
    have h1 := hat A hA
    have h2 : cut G A ⊆ B := by
      intro e he
      by_contra heB
      have heG : e ∈ G := by
        simp only [cut, mem_filter] at he; exact he.1
      have heH : e ∈ cut H A := cut_sub H G A hG he
      exact (Finset.disjoint_left.mp hdisj) heG (mem_sdiff.mpr ⟨heH, heB⟩)
    have := Finset.card_le_card h2
    omega

lemma atLeast_mono {n : ℕ} (G : Graph n) (k : ℕ) (h : atLeast G (k + 1)) : atLeast G k :=
  fun A hA => le_trans (Nat.le_succ k) (h A hA)

lemma countAt_eq {n : ℕ} (H : Graph n) (k j : ℕ) :
    countAt H k j = (((levelGraphs H k).filter fun G => G.card = j).card : ℤ) := by
  classical
  have hk : ∀ k' : ℕ, avoid H j ∅ (forbidden H k').toList =
      ((((H.powersetCard j).filter (fun G => atLeast G k'))).card : ℤ) := by
    intro k'
    rw [avoid_eq, Finset.sdiff_empty]
    congr 2
    apply Finset.filter_congr
    intro G hG
    exact hit_iff H k' G (mem_powersetCard.mp hG).1
  unfold countAt
  rw [hk, hk]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (H.powersetCard j).filter (fun G => atLeast G k)) (fun G => atLeast G (k + 1))
  have e1 : ((H.powersetCard j).filter (fun G => atLeast G k)).filter (fun G => atLeast G (k + 1))
      = (H.powersetCard j).filter (fun G => atLeast G (k + 1)) := by
    ext G
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, atLeast_mono G k h3⟩, h3⟩
  have e2 : ((H.powersetCard j).filter (fun G => atLeast G k)).filter (fun G => ¬ atLeast G (k + 1))
      = (levelGraphs H k).filter fun G => G.card = j := by
    ext G
    simp only [levelGraphs, mem_filter, mem_powerset, mem_powersetCard]
    tauto
  rw [e1, e2] at hsplit
  omega

lemma fiber_sum {n : ℕ} (L : Finset (Graph n)) (m : ℕ) (hL : ∀ G ∈ L, G.card ≤ m) (φ : ℕ → ℝ) :
    ∑ G ∈ L, φ G.card =
      ∑ j ∈ range (m + 1), (((L.filter (fun G => G.card = j)).card : ℕ) : ℝ) * φ j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := L) (t := range (m + 1)) (g := fun G => G.card)
    (fun G hG => mem_range.mpr (Nat.lt_succ_of_le (hL G hG)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (fun G hG => by rw [(mem_filter.mp hG).2]), Finset.sum_const,
    nsmul_eq_mul]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_254753.main := by
  classical
  intro n _ H k
  have hsub : ∀ G ∈ OMA.S_mo_254753.levelGraphs H k, G.card ≤ H.card := by
    intro G hG
    simp only [OMA.S_mo_254753.levelGraphs, Finset.mem_filter, Finset.mem_powerset] at hG
    exact Finset.card_le_card hG.1
  refine ⟨ZetaAux.countAt_eq H k, ?_⟩
  intro p _ _ _
  have hm : ∀ j, OMA.S_mo_254753.massAt H k j p =
      (((((OMA.S_mo_254753.levelGraphs H k).filter fun G => G.card = j).card : ℕ)) : ℝ) *
        (p ^ j * (1 - p) ^ (H.card - j)) := by
    intro j
    rw [OMA.S_mo_254753.massAt, ZetaAux.countAt_eq]
    push_cast
    ring
  have hD : ∑ G ∈ OMA.S_mo_254753.levelGraphs H k, OMA.S_mo_254753.weight H G p =
      ∑ j ∈ Finset.range (H.card + 1), OMA.S_mo_254753.massAt H k j p := by
    unfold OMA.S_mo_254753.weight
    rw [ZetaAux.fiber_sum (OMA.S_mo_254753.levelGraphs H k) H.card hsub
      (fun j => p ^ j * (1 - p) ^ (H.card - j))]
    exact Finset.sum_congr rfl fun j _ => (hm j).symm
  have hN : ∑ G ∈ OMA.S_mo_254753.levelGraphs H k, (G.card : ℝ) * OMA.S_mo_254753.weight H G p =
      ∑ j ∈ Finset.range (H.card + 1), (j : ℝ) * OMA.S_mo_254753.massAt H k j p := by
    unfold OMA.S_mo_254753.weight
    rw [ZetaAux.fiber_sum (OMA.S_mo_254753.levelGraphs H k) H.card hsub
      (fun j => (j : ℝ) * (p ^ j * (1 - p) ^ (H.card - j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hm]; ring
  rw [hD, hN]
