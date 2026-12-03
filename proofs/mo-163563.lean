import OMAStatements.S_mo_163563

open Filter Topology OMA.S_mo_163563 in
theorem OMA.solution : type_of% @OMA.S_mo_163563.main := by
  intro G K _ _ _ _ _
  have hsum : ∀ f : G → K, Vanishes f → Summable f := fun f hf =>
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f).2 hf
  refine ⟨fun f hf => (hsum f hf).hasSum, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f h hf hh
    exact (hsum f hf).tsum_add (hsum h hh)
  · intro a f hf
    exact tsum_mul_left
  · intro g f hf
    exact (Equiv.mulLeft g).tsum_eq f
  · intro g
    exact tsum_ite_eq g 1
  · intro f r hf hr
    exact IsUltrametricDist.norm_tsum_le_of_forall_le hr
  · constructor
    · intro hG
      refine ⟨fun _ => 1, ?_, ⟨1, one_ne_zero⟩, fun _ _ => rfl⟩
      show Tendsto _ _ _
      rw [Filter.cofinite_eq_bot]
      exact tendsto_bot
    · rintro ⟨w, hw, ⟨x, hx⟩, hinv⟩
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      have hc : ∀ g, w g = w 1 := fun g => by simpa using hinv g 1
      have hw' : Tendsto (fun _ : G => w 1) cofinite (𝓝 0) := by
        have : w = fun _ => w 1 := funext hc
        rw [this] at hw; exact hw
      have h0 : w 1 = 0 := tendsto_const_nhds_iff.1 hw'
      exact hx (by rw [hc x, h0])
