import OMAStatements.S_mo_369125

namespace ZetaAux

open OMA.S_mo_369125 Filter

lemma expectedF_eq (m : ℕ) (x : Fin m → ℝ) (a : ℝ) (n : ℕ) (_hm : 0 < m) :
    expectedF m x a n = ((∑ i, (1 - a * x i ^ 2) ^ 2) / m) ^ n := by
  unfold expectedF
  have h1 : ∀ t : Fin n → Fin m, (∏ j, (1 - a * x (t j) ^ 2)) ^ 2 =
      ∏ j, (1 - a * x (t j) ^ 2) ^ 2 := fun t => by rw [Finset.prod_pow]
  simp_rw [h1]
  rw [div_pow, ← Fintype.sum_pow (fun i => (1 - a * x i ^ 2) ^ 2) n]

lemma r_eq (m : ℕ) (x : Fin m → ℝ) (a : ℝ) (hm : 0 < m) :
    (∑ i, (1 - a * x i ^ 2) ^ 2) / m = 1 - 2 * a * moment m x 2 + a ^ 2 * moment m x 4 := by
  unfold moment
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : ∑ i, (1 - a * x i ^ 2) ^ 2 = m - 2 * a * ∑ i, x i ^ 2 + a ^ 2 * ∑ i, x i ^ 4 := by
    have e : ∀ i, (1 - a * x i ^ 2) ^ 2 = 1 - 2 * a * x i ^ 2 + a ^ 2 * x i ^ 4 := fun i => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  rw [this]
  field_simp

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_369125.main := by
  intro m x ⟨i0, hi0⟩ a ha
  have hm : 0 < m := Fin.pos i0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set r : ℝ := (∑ i, (1 - a * x i ^ 2) ^ 2) / (m : ℝ) with hrdef
  have hr0 : 0 ≤ r := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hmr.le
  have hfun : OMA.S_mo_369125.expectedF m x a = fun n => r ^ n :=
    funext fun n => ZetaAux.expectedF_eq m x a n hm
  have hE4 : 0 < OMA.S_mo_369125.moment m x 4 := by
    unfold OMA.S_mo_369125.moment
    apply div_pos _ hmr
    calc (0 : ℝ) < x i0 ^ 4 := by positivity
      _ ≤ ∑ i, x i ^ 4 :=
        Finset.single_le_sum (f := fun i => x i ^ 4) (fun i _ => by positivity) (Finset.mem_univ i0)
  have hr : r = 1 - 2 * a * OMA.S_mo_369125.moment m x 2 + a ^ 2 * OMA.S_mo_369125.moment m x 4 :=
    ZetaAux.r_eq m x a hm
  have key : r ≤ 1 ↔ a ≤ 2 * OMA.S_mo_369125.moment m x 2 / OMA.S_mo_369125.moment m x 4 := by
    rw [le_div_iff₀ hE4, hr]
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      nlinarith [mul_pos ha (sub_pos.mpr hc)]
    · intro h
      nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  rw [hfun, ← key]
  constructor
  · rintro ⟨L, hL⟩
    by_contra hlt
    push_neg at hlt
    exact not_tendsto_atTop_of_tendsto_nhds hL (tendsto_pow_atTop_atTop_of_one_lt hlt)
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact ⟨0, tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hlt⟩
    · exact ⟨1, by simp [heq]⟩
