import OMAStatements.S_mo_375620

open scoped MvPowerSeries.WithPiTopology

namespace ZetaAux

open OMA.S_mo_375620

theorem coeff_term (n : ℕ) (hJ : ({0, n + 1} : Finset ℕ).card = 1 + 1) :
    MvPowerSeries.coeff (Finsupp.single 0 1) (term 1 ⟨{0, n + 1}, hJ⟩) = -1 := by
  classical
  unfold term
  rw [map_zsmul, map_sum]
  rw [Finset.sum_pair (by omega)]
  have hne : (Finsupp.single 0 1 : ℕ →₀ ℕ) ≠ Finsupp.single (n + 1) 1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  simp [MvPowerSeries.coeff_X, hne]

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375620.main) := by
  rintro ⟨inner, e₁, h1, -, -⟩
  have h := h1 1
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at h
  have h0 := (h (Finsupp.single 0 1)).summable.tendsto_cofinite_zero
  have hev : ∀ᶠ J in Filter.cofinite,
      MvPowerSeries.coeff (Finsupp.single 0 1) (OMA.S_mo_375620.term 1 J) = 0 := by
    have hmem : ({0} : Set ℤ) ∈ nhds (0 : ℤ) := (isOpen_discrete _).mem_nhds rfl
    exact h0 hmem
  rw [Filter.eventually_cofinite] at hev
  have hcard : ∀ n : ℕ, ({0, n + 1} : Finset ℕ).card = 1 + 1 := by
    intro n
    rw [Finset.card_pair (by omega)]
  have hinf : {J : {J : Finset ℕ // J.card = 1 + 1} |
      ¬ MvPowerSeries.coeff (Finsupp.single 0 1) (OMA.S_mo_375620.term 1 J) = 0}.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (⟨{0, n + 1}, hcard n⟩ : {J : Finset ℕ // J.card = 1 + 1})) ?_ ?_
    · intro a b hab
      have h2 : ({0, a + 1} : Finset ℕ) = {0, b + 1} := congrArg Subtype.val hab
      have : a + 1 ∈ ({0, b + 1} : Finset ℕ) := by rw [← h2]; simp
      simp at this
      omega
    · intro n
      show ¬ _ = _
      rw [ZetaAux.coeff_term n (hcard n)]
      norm_num
  exact hinf hev
