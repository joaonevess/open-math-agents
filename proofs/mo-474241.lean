import OMAStatements.S_mo_474241

namespace A5Aux

open OMA.S_mo_474241

lemma split_log (s a b : ℝ) (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b) :
    s * Real.log (s / a) = s * Real.log (s / b) + s * Real.log (b / a) := by
  rcases hs.eq_or_lt with h | h
  · subst h; simp
  · have : s / a = (s / b) * (b / a) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    ring

lemma gibbs (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) : p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h | h
  · subst h; simp; exact hq.le
  · have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < p / q by positivity)
    have h2 : p * (1 - (p / q)⁻¹) = p - q := by field_simp
    calc p - q = p * (1 - (p / q)⁻¹) := h2.symm
      _ ≤ p * Real.log (p / q) := by gcongr

lemma kl_eq (x r : ℝ) (hx : 0 < x) (hx4 : x ≤ 1/4) (hr0 : 0 ≤ r) (hr1 : r ≤ 1/2) :
    kl ((x+1/2)^2) (x^2) (3/4 - x - 2*x^2) r =
      2 * (r * Real.log (r / (4/3*x*(x+1/2)))) +
      (1 - 2*r) * Real.log ((1 - 2*r) / (1 - 2*(4/3*x*(x+1/2)))) + Real.log (4/3) := by
  have hu : 0 < (x+1/2)^2 := by positivity
  have hv : 0 < x^2 := by positivity
  have hw : 0 < 3/4 - x - 2*x^2 := by nlinarith
  have hm : 0 < 4/3*x*(x+1/2) := by positivity
  have hm' : 0 < 1 - 2*(4/3*x*(x+1/2)) := by nlinarith
  unfold kl
  rw [split_log r _ (4/3*x*(x+1/2)) hr0 hu hm, split_log r _ (4/3*x*(x+1/2)) hr0 hv hm,
    split_log (1 - 2*r) _ (1 - 2*(4/3*x*(x+1/2))) (by linarith) hw hm']
  have e1 : Real.log (4/3*x*(x+1/2) / (x+1/2)^2) + Real.log (4/3*x*(x+1/2) / x^2) =
      2 * Real.log (4/3) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have : 4/3*x*(x+1/2) / (x+1/2)^2 * (4/3*x*(x+1/2) / x^2) = (4/3)^2 := by
      field_simp
    rw [this, Real.log_pow]; norm_num
  have e2 : (1 - 2*(4/3*x*(x+1/2))) / (3/4 - x - 2*x^2) = 4/3 := by
    rw [div_eq_iff hw.ne']; ring
  rw [e2]
  have : r * Real.log (4/3*x*(x+1/2) / (x+1/2)^2) + r * Real.log (4/3*x*(x+1/2) / x^2) =
      r * (2 * Real.log (4/3)) := by rw [← e1]; ring
  linear_combination this

lemma kl_min (x : ℝ) (hx : 0 < x) (hx4 : x ≤ 1/4) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1/2) :
    kl ((x+1/2)^2) (x^2) (3/4 - x - 2*x^2) (4/3*x*(x+1/2)) ≤
      kl ((x+1/2)^2) (x^2) (3/4 - x - 2*x^2) r := by
  have hm : 0 < 4/3*x*(x+1/2) := by positivity
  have hm' : 0 < 1 - 2*(4/3*x*(x+1/2)) := by nlinarith
  have hm1 : 4/3*x*(x+1/2) ≤ 1/2 := by nlinarith
  rw [kl_eq x r hx hx4 hr0 hr1, kl_eq x _ hx hx4 hm.le hm1]
  simp
  have g1 := gibbs r (4/3*x*(x+1/2)) hr0 hm
  have g2 := gibbs (1 - 2*r) (1 - 2*(4/3*x*(x+1/2))) (by linarith) hm'
  nlinarith

lemma hell_least (x : ℝ) (hx : 0 < x) (hx4 : x ≤ 1/4) :
    IsLeast (hell ((x+1/2)^2) (x^2) (3/4 - x - 2*x^2) '' Set.Icc (0:ℝ) (1/2))
      (2 - 2 * Real.sqrt (7/8)) := by
  have hw : 0 < 3/4 - x - 2*x^2 := by nlinarith
  set w : ℝ := 3/4 - x - 2*x^2 with hwdef
  have hsu : Real.sqrt ((x+1/2)^2) = x + 1/2 := Real.sqrt_sq (by positivity)
  have hsv : Real.sqrt (x^2) = x := Real.sqrt_sq hx.le
  have hγ : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have hγ0 : 0 ≤ Real.sqrt w := Real.sqrt_nonneg _
  set γ : ℝ := Real.sqrt w with hγdef
  set a : ℝ := 2*x + 1/2 with hadef
  have ha0 : 0 < a := by positivity
  have hell_form : ∀ r, hell ((x+1/2)^2) (x^2) w r = 2 - 2 * (a * Real.sqrt r + γ * Real.sqrt (1 - 2*r)) := by
    intro r
    unfold hell
    rw [hsu, hsv]
    have : x + 1/2 + x = a := by rw [hadef]; ring
    rw [this]
  have key : a^2/2 + w = 7/8 := by rw [hadef, hwdef]; ring
  constructor
  · set r0 : ℝ := a^2 / (2 * (a^2 + 2*w)) with hr0
    have hden : 0 < a^2 + 2*w := by positivity
    have hr0nn : 0 ≤ r0 := by positivity
    have hr0le : r0 ≤ 1/2 := by
      rw [hr0, div_le_iff₀ (by positivity)]; nlinarith
    have h1r : 0 ≤ 1 - 2*r0 := by linarith
    refine ⟨r0, ⟨hr0nn, hr0le⟩, ?_⟩
    rw [hell_form]
    set s0 := Real.sqrt r0 with hs0
    set t0 := Real.sqrt (1 - 2*r0) with ht0
    have hs0sq : s0^2 = r0 := Real.sq_sqrt hr0nn
    have ht0sq : t0^2 = 1 - 2*r0 := Real.sq_sqrt h1r
    have hs0nn : 0 ≤ s0 := Real.sqrt_nonneg _
    have ht0nn : 0 ≤ t0 := Real.sqrt_nonneg _
    have hrel : a * t0 = 2 * γ * s0 := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity)]
      have e : a^2 * (1 - 2*r0) = 4 * w * r0 := by
        rw [hr0]; field_simp; ring
      calc (a * t0)^2 = a^2 * t0^2 := by ring
        _ = a^2 * (1 - 2*r0) := by rw [ht0sq]
        _ = 4 * w * r0 := e
        _ = (2 * γ * s0)^2 := by rw [mul_pow, mul_pow, hγ, hs0sq]; ring
    have hsq : (a * s0 + γ * t0)^2 = 7/8 := by
      have : (a * s0 + γ * t0)^2 = (a^2/2 + γ^2) * (2*s0^2 + t0^2) - (1/2) * (a * t0 - 2*γ*s0)^2 := by ring
      rw [this, hrel, hγ, hs0sq, ht0sq, key]; ring
    have : Real.sqrt (7/8) = a * s0 + γ * t0 := by
      rw [← hsq]; exact Real.sqrt_sq (by positivity)
    rw [this]
  · rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    rw [hell_form]
    have h1r : 0 ≤ 1 - 2*r := by linarith
    have hs0sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
    have ht0sq : Real.sqrt (1 - 2*r) ^ 2 = 1 - 2*r := Real.sq_sqrt h1r
    set s := Real.sqrt r
    set t := Real.sqrt (1 - 2*r)
    have hle : a * s + γ * t ≤ Real.sqrt (7/8) := by
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      have : (a * s + γ * t)^2 = (a^2/2 + γ^2) * (2*s^2 + t^2) - (1/2) * (a * t - 2*γ*s)^2 := by ring
      rw [this, hγ, hs0sq, ht0sq, key]
      nlinarith [sq_nonneg (a * t - 2*γ*s)]
    linarith

end A5Aux

theorem OMA.solution : type_of% @OMA.S_mo_474241.main := by
  intro L
  have hE : 0 < Real.exp L := Real.exp_pos L
  set x : ℝ := min (1/4) (Real.exp L / 4) with hxdef
  have hx : 0 < x := lt_min (by norm_num) (by positivity)
  have hx4 : x ≤ 1/4 := min_le_left _ _
  have hxE : x ≤ Real.exp L / 4 := min_le_right _ _
  have hw : 0 < 3/4 - x - 2*x^2 := by nlinarith
  have hm : 0 < 4/3*x*(x+1/2) := by positivity
  have hm1 : 4/3*x*(x+1/2) ≤ 1/2 := by nlinarith
  refine ⟨(x+1/2)^2, x^2, 3/4 - x - 2*x^2, 4/3*x*(x+1/2), by positivity, by positivity, hw,
    by ring, ⟨hm.le, hm1⟩, ?_, A5Aux.hell_least x hx hx4, ?_⟩
  · intro r hr
    exact A5Aux.kl_min x hx hx4 r hr.1 hr.2
  · rw [Real.log_lt_iff_lt_exp (by positivity)]
    have e : 4/3*x*(x+1/2) / (x+1/2)^2 = 4/3*x/(x+1/2) := by
      field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    nlinarith
