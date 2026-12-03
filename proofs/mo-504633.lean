import OMAStatements.S_mo_504633

namespace ZetaAux

open MeasureTheory Metric
open scoped Pointwise

theorem vol_homothety {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : 0 ≤ s)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    volume (AffineMap.homothety x s '' K) = ENNReal.ofReal (s ^ n) * volume K := by
  rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin, abs_pow, abs_of_nonneg hs]

theorem upper_sub {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hK : Convex ℝ K)
    (c : EuclideanSpace ℝ (Fin n)) (r ρ : ℝ) (hr : 0 ≤ r) (hρ : 0 < ρ)
    (hc : closedBall c ρ ⊆ K) :
    K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ AffineMap.homothety c (1 + r / ρ) '' K := by
  intro x hx
  obtain ⟨k, hk, b, hb, rfl⟩ := Set.mem_add.1 hx
  have hbn : ‖b‖ ≤ r := by simpa using hb
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst h0
    have : b = 0 := norm_le_zero_iff.1 hbn
    subst this
    exact ⟨k, hk, by simp [AffineMap.homothety_apply]⟩
  · have hr0 : r ≠ 0 := hpos.ne'
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have hz : c + (ρ / r) • b ∈ closedBall c ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      calc ρ / r * ‖b‖ ≤ ρ / r * r := by gcongr
        _ = ρ := by field_simp
    have hs1 : 1 ≤ 1 + r / ρ := by
      have : 0 ≤ r / ρ := by positivity
      linarith
    have hmem : (1 + r / ρ)⁻¹ • k + (1 - (1 + r / ρ)⁻¹) • (c + (ρ / r) • b) ∈ K := by
      apply hK hk (hc hz)
      · positivity
      · have : (1 + r / ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
        linarith
      · ring
    refine ⟨_, hmem, ?_⟩
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    match_scalars <;> field_simp <;> ring

theorem lower_sub {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (d : EuclideanSpace ℝ (Fin n)) (r R : ℝ) (hr : 0 ≤ r) (hR : 0 < R)
    (hd : K ⊆ closedBall d R) :
    AffineMap.homothety d (1 + r / R) '' K ⊆ K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
  rintro _ ⟨k, hk, rfl⟩
  refine Set.mem_add.2 ⟨k, hk, (r / R) • (k - d), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖k - d‖ ≤ R := by simpa [dist_eq_norm] using hd hk
    calc r / R * ‖k - d‖ ≤ r / R * R := by gcongr
      _ = r := by field_simp
  · simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module

end ZetaAux

open MeasureTheory Metric
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hKc hKconv c d r ρ R hr hρ hR hc hd
  intro V W
  have hVfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hWfin : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
    (hKc.add (isCompact_closedBall 0 r)).measure_lt_top.ne
  have hs1 : 0 ≤ 1 + r / ρ := by positivity
  have hs2 : 0 ≤ 1 + r / R := by positivity
  have hup : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≤
      ENNReal.ofReal ((1 + r / ρ) ^ n) * volume K := by
    rw [← ZetaAux.vol_homothety c _ hs1]
    exact measure_mono (ZetaAux.upper_sub K hKconv c r ρ hr hρ hc)
  have hlo : ENNReal.ofReal ((1 + r / R) ^ n) * volume K ≤
      volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
    rw [← ZetaAux.vol_homothety d _ hs2]
    exact measure_mono (ZetaAux.lower_sub K d r R hr hR hd)
  have hup' : W ≤ (1 + r / ρ) ^ n * V := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hlo' : (1 + r / R) ^ n * V ≤ W := by
    have := ENNReal.toReal_mono hWfin hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  constructor <;> nlinarith [hup', hlo']
