import OMAStatements.S_mo_110972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_110972.main := by
  intro X _ N A hAm hcov hmeas
  choose μ hprob hatom hpos using hmeas
  let w : ℕ → ENNReal := fun i => (2⁻¹ : ENNReal) ^ (i + 1)
  have hw0 : ∀ i, w i ≠ 0 := fun i => pow_ne_zero _ (by simp)
  have hw : ∑' i, w i = 1 := by
    have h1 : ∑' i : ℕ, (2⁻¹ : ENNReal) ^ (i + 1) = 2⁻¹ * ∑' i : ℕ, (2⁻¹ : ENNReal) ^ i := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun i => ?_
      ring
    simp only [w]
    rw [h1, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  let ν : MeasureTheory.Measure X := MeasureTheory.Measure.sum fun i => w i • μ i
  have hν : ∀ s, MeasurableSet s → ν s = ∑' i, w i * μ i s := by
    intro s hs
    simp [ν, MeasureTheory.Measure.sum_apply _ hs]
  have hprobν : MeasureTheory.IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν _ MeasurableSet.univ]
    have : ∀ i, μ i Set.univ = 1 := fun i => (hprob i).measure_univ
    simp [this, hw]
  refine ⟨ν, hprobν, ?_, ?_⟩
  · intro E hE hνE
    have : ∃ i, μ i E ≠ 0 := by
      by_contra hcon
      apply hνE
      rw [hν E hE]
      have hz : ∀ i, μ i E = 0 := fun i => by
        by_contra h
        exact hcon ⟨i, h⟩
      simp [hz]
    obtain ⟨i, hi⟩ := this
    obtain ⟨F, hFE, hFm, hF1, hF2⟩ := hatom i E hE hi
    refine ⟨F, hFE, hFm, ?_, ?_⟩
    · intro h0
      rw [hν F hFm] at h0
      have h1 : w i * μ i F = 0 := by
        have := ENNReal.tsum_eq_zero.mp h0 i
        exact this
      rcases mul_eq_zero.mp h1 with h | h
      · exact hw0 i h
      · exact hF1 h
    · intro h0
      rw [hν _ (hE.diff hFm)] at h0
      have h1 : w i * μ i (E \ F) = 0 := ENNReal.tsum_eq_zero.mp h0 i
      rcases mul_eq_zero.mp h1 with h | h
      · exact hw0 i h
      · exact hF2 h
  · intro E hE hνE
    by_contra hEN
    obtain ⟨i, hi⟩ := hcov E hE hEN
    have h0 := ENNReal.tsum_eq_zero.mp ((hν E hE) ▸ hνE) i
    rcases mul_eq_zero.mp h0 with h | h
    · exact hw0 i h
    · apply hpos i
      have h2 : μ i (A i) ≤ μ i E := MeasureTheory.measure_mono hi
      rw [h] at h2
      exact nonpos_iff_eq_zero.mp h2
