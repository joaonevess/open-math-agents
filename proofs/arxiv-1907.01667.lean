import OMAStatements.S_arxiv_1907_01667

open OMA.S_arxiv_1907_01667

namespace ZetaAux

lemma aux {V : Type*} [DecidableEq V] (K : Finset (Finset V)) (hK : IsComplex K)
    (hex : ∃ s ∈ K, s.card = 3)
    (hE : ∀ e ∈ K, e.card = 2 → 2 ≤ (K.filter (fun t => t.card = 3 ∧ e ⊆ t)).card)
    (hchi : chi K ≤ 2) :
    (rho (chi K) : ℤ) ≤ numSimplices K 0 ∧
      2 * (numSimplices K 0 : ℤ) - 2 * chi K ≤ numSimplices K 2 := by
  have ha : numSimplices K 0 = (K.filter (fun s => s.card = 1)).card := rfl
  have he : numSimplices K 1 = (K.filter (fun s => s.card = 2)).card := rfl
  have ht : numSimplices K 2 = (K.filter (fun s => s.card = 3)).card := rfl
  set P := K.filter (fun s => s.card = 1) with hP
  set E := K.filter (fun s => s.card = 2) with hEdef
  set T := K.filter (fun s => s.card = 3) with hTdef
  set Vs : Finset V := P.biUnion id with hVs
  have hVs_le : Vs.card ≤ P.card := by
    have := Finset.card_biUnion_le_card_mul P id 1 (fun s hs => by
      have := (Finset.mem_filter.1 hs).2
      simp only [id]; omega)
    simpa using this
  have hv : ∀ s ∈ K, s ⊆ Vs := by
    intro s hs v hvs
    refine Finset.mem_biUnion.mpr ⟨{v}, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    exact hK.2 s hs {v} (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
  have hE_le : E.card ≤ Vs.card.choose 2 := by
    have hsub : E ⊆ Vs.powersetCard 2 := fun e he' =>
      Finset.mem_powersetCard.mpr ⟨hv e (Finset.mem_filter.1 he').1, (Finset.mem_filter.1 he').2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard])
  have hA : E.card * 2 ≤ T.card * 3 := by
    refine Finset.card_mul_le_card_mul (fun e t => e ⊆ t) (fun e he' => ?_) (fun t ht' => ?_)
    · have hh := hE e (Finset.mem_filter.1 he').1 (Finset.mem_filter.1 he').2
      have : T.bipartiteAbove (fun e t => e ⊆ t) e = K.filter (fun t => t.card = 3 ∧ e ⊆ t) := by
        ext t'
        simp only [Finset.mem_bipartiteAbove, hTdef, Finset.mem_filter]
        tauto
      rw [this]; exact hh
    · have hsub : E.bipartiteBelow (fun e t => e ⊆ t) t ⊆ t.powersetCard 2 := by
        intro e he'
        rw [Finset.mem_bipartiteBelow] at he'
        exact Finset.mem_powersetCard.mpr ⟨he'.2, (Finset.mem_filter.1 he'.1).2⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_powersetCard, (Finset.mem_filter.1 ht').2]
      rfl
  have h4 : 4 ≤ Vs.card := by
    obtain ⟨t0, ht0K, ht0c⟩ := hex
    obtain ⟨e0, he0⟩ : (t0.powersetCard 2).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
    rw [Finset.mem_powersetCard] at he0
    have he0K : e0 ∈ K := hK.2 t0 ht0K e0 he0.1 (Finset.card_pos.mp (by omega))
    have h2 := hE e0 he0K he0.2
    obtain ⟨t1, ht1, t2, ht2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (K.filter (fun t => t.card = 3 ∧ e0 ⊆ t)).card)
    rw [Finset.mem_filter] at ht1 ht2
    have hu : 3 < (t1 ∪ t2).card := by
      by_contra hcon
      have h1 : t1 = t1 ∪ t2 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
        (by rw [ht1.2.1]; omega)
      have h2' : t2 = t1 ∪ t2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
        (by rw [ht2.2.1]; omega)
      exact hne (h1.trans h2'.symm)
    exact hu.trans_le (Finset.card_le_card (Finset.union_subset (hv t1 ht1.1) (hv t2 ht2.1)))
  have hch : 2 * Vs.card.choose 2 = Vs.card * (Vs.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have ha4 : 4 ≤ P.card := h4.trans hVs_le
  have hBn : 2 * E.card ≤ P.card * (P.card - 1) := by
    have h1 : Vs.card.choose 2 ≤ P.card.choose 2 := Nat.choose_le_choose 2 hVs_le
    have h2 : 2 * P.card.choose 2 = P.card * (P.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    omega
  have hchi_eq : chi K = (P.card : ℤ) - E.card + T.card := by
    unfold chi; rw [ha, he, ht]
  have hBr : (2 * E.card : ℝ) ≤ P.card * (P.card - 1) := by
    have : ((2 * E.card : ℕ) : ℝ) ≤ ((P.card * (P.card - 1) : ℕ) : ℝ) := by exact_mod_cast hBn
    have h1 : 1 ≤ P.card := by omega
    push_cast [Nat.cast_sub h1] at this
    linarith
  have hAr : (E.card : ℝ) * 2 ≤ T.card * 3 := by exact_mod_cast hA
  refine ⟨?_, ?_⟩
  · rw [ha]
    have : rho (chi K) ≤ P.card := by
      unfold rho
      rw [Nat.ceil_le]
      have hcr : ((chi K : ℤ) : ℝ) = (P.card : ℝ) - E.card + T.card := by
        rw [hchi_eq]; push_cast; ring
      have ha4r : (4 : ℝ) ≤ P.card := by exact_mod_cast ha4
      have hs : Real.sqrt (49 - 24 * ((chi K : ℤ) : ℝ)) ≤ 2 * P.card - 7 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by linarith, ?_⟩
        rw [hcr]
        nlinarith
      linarith
    exact_mod_cast this
  · rw [ha, ht, hchi_eq]
    have : (E.card : ℤ) * 2 ≤ T.card * 3 := by exact_mod_cast hA
    omega

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01667.main := by
  intro V _ K hK h3 hex hconn hE hchi
  exact ZetaAux.aux K hK hex hE hchi
