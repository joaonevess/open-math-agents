import OMAStatements.S_mo_363924

namespace ZetaAux363924

open OMA.S_mo_363924 Filter Topology Asymptotics

theorem hasDerivAt_maxpow (n : ℕ) (hn : 2 ≤ n) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ n) ((n : ℝ) * (max 0 y) ^ (n - 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h1 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 y] fun y : ℝ => (max 0 y) ^ n := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      have : max 0 z = 0 := max_eq_left (le_of_lt hz)
      simp [this, zero_pow (by omega : n ≠ 0)]
    have := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h1.symm
    have h2 : max 0 y = 0 := max_eq_left hy.le
    simpa [h2, zero_pow (by omega : n - 1 ≠ 0)] using this
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h3 : (fun h : ℝ => (max 0 h) ^ n) =O[𝓝 0] fun h : ℝ => h ^ n := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
      simp only [norm_pow, Real.norm_eq_abs, one_mul]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_of_nonneg (le_max_left _ _)]
      rcases le_total 0 h with h0 | h0
      · rw [max_eq_right h0, abs_of_nonneg h0]
      · rw [max_eq_left h0]; exact abs_nonneg _
    have := h3.trans_isLittleO (isLittleO_pow_id (by omega : 1 < n))
    simpa [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0)] using this
  · have h1 : (fun y : ℝ => y ^ n) =ᶠ[𝓝 y] fun y : ℝ => (max 0 y) ^ n := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      have : max 0 z = z := max_eq_right (le_of_lt hz)
      simp [this]
    have := (hasDerivAt_pow n y).congr_of_eventuallyEq h1.symm
    have h2 : max 0 y = y := max_eq_right hy.le
    simpa [h2] using this

theorem hd3 (ε C x : ℝ) : HasDerivAt (u ε C) ((max 0 (x + C)) ^ 2 / 4) x := by
  have h := HasDerivAt.comp_add_const x C (hasDerivAt_maxpow 3 (by norm_num) (x + C))
  have h2 := (h.div_const 12).const_add ε
  show HasDerivAt (fun x => ε + (max 0 (x + C)) ^ 3 / 12) _ x
  refine h2.congr_deriv ?_
  norm_num <;> ring

theorem hd2 (C x : ℝ) : HasDerivAt (fun x => (max 0 (x + C)) ^ 2 / 4) (max 0 (x + C) / 2) x := by
  have h := HasDerivAt.comp_add_const x C (hasDerivAt_maxpow 2 le_rfl (x + C))
  have h2 := h.div_const 4
  refine h2.congr_deriv ?_
  norm_num <;> ring

theorem deriv_u (ε C : ℝ) : deriv (u ε C) = fun x => (max 0 (x + C)) ^ 2 / 4 :=
  funext fun x => (hd3 ε C x).deriv

theorem deriv_deriv_u (ε C : ℝ) : deriv (deriv (u ε C)) = fun x => max 0 (x + C) / 2 := by
  rw [deriv_u]
  exact funext fun x => (hd2 C x).deriv

theorem contDiff_u (ε C : ℝ) : ContDiff ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) (u ε C) := by
  have h2 : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd3 ε C x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨?_, ?_⟩
  · rw [deriv_u]; exact fun x => (hd2 C x).differentiableAt
  · rw [deriv_deriv_u]; fun_prop

end ZetaAux363924

theorem OMA.solution : type_of% @OMA.S_mo_363924.main := by
  refine ⟨⟨1, 1, one_pos, le_rfl, ?_⟩, ?_⟩
  · intro M p x N hN
    have : OMA.S_mo_363924.F (M + N) p x - OMA.S_mo_363924.F M p x = N := by
      simp [OMA.S_mo_363924.F]
    rw [this]; constructor <;> linarith
  · intro K hK
    have hε : 0 < (9 / 256 : ℝ) / (K + 1) := by positivity
    refine ⟨(9 / 256 : ℝ) / (K + 1), hε, ZetaAux363924.contDiff_u _ _, ?_, ?_, ?_⟩
    · intro x _
      have : 0 ≤ max 0 (x + 1 / 4) ^ 3 := pow_nonneg (le_max_left _ _) 3
      unfold OMA.S_mo_363924.u
      positivity
    · intro x
      rw [ZetaAux363924.deriv_deriv_u, ZetaAux363924.deriv_u]
      have hm : 0 ≤ max 0 (x + 1 / 4) := le_max_left _ _
      have h1 : |max 0 (x + 1 / 4) ^ 2 / 4| = (max 0 (x + 1 / 4) / 2) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]; ring
      unfold OMA.S_mo_363924.F
      rw [h1, Real.sqrt_sq (by positivity), sub_self]
    · have e1 : ∀ ε : ℝ, OMA.S_mo_363924.u ε (1 / 4) (1 / 2) = ε + 9 / 256 := by
        intro ε
        unfold OMA.S_mo_363924.u
        rw [max_eq_right (by norm_num)]
        norm_num
      have e2 : ∀ ε : ℝ, OMA.S_mo_363924.u ε (1 / 4) (-1 / 2) = ε := by
        intro ε
        unfold OMA.S_mo_363924.u
        rw [max_eq_left (by norm_num)]
        norm_num
      rw [e1, e2, lt_div_iff₀ hε]
      have hk : (9 / 256 : ℝ) / (K + 1) * (K + 1) = 9 / 256 := by field_simp
      nlinarith
