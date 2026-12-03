import OMAStatements.S_mo_126478

open MeasureTheory

namespace ZetaAux

open MeasureTheory

theorem keyL (t c : ℝ) (q w : ℝ → ℝ) (ht : 0 < t)
    (hq : IntervalIntegrable q volume 0 t)
    (hw : IntervalIntegrable w volume 0 t)
    (hq0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ q s)
    (hw0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ w s)
    (hqw : ∀ s ∈ Set.Icc 0 t, |q s - c| ≤ s ^ 2 * w s)
    (s1 : ℝ) (h0 : 0 ≤ s1) (h1 : s1 ≤ t) :
    c * s1 - s1 ^ 2 * (∫ s in (0:ℝ)..t, w s) ≤ ∫ s in (0:ℝ)..t, q s := by
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → Set.uIcc a b ⊆ Set.uIcc 0 t := by
    intro a b ha hab hb
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le ht.le]
    exact Set.Icc_subset_Icc ha hb
  have hq1 : IntervalIntegrable q volume 0 s1 := hq.mono_set (hsub 0 s1 le_rfl h0 h1)
  have hq2 : IntervalIntegrable q volume s1 t := hq.mono_set (hsub s1 t h0 h1 le_rfl)
  have hw1 : IntervalIntegrable w volume 0 s1 := hw.mono_set (hsub 0 s1 le_rfl h0 h1)
  have hw2 : IntervalIntegrable w volume s1 t := hw.mono_set (hsub s1 t h0 h1 le_rfl)
  have hqsplit : ∫ s in (0:ℝ)..t, q s = (∫ s in (0:ℝ)..s1, q s) + ∫ s in s1..t, q s :=
    (intervalIntegral.integral_add_adjacent_intervals hq1 hq2).symm
  have hwsplit : ∫ s in (0:ℝ)..t, w s = (∫ s in (0:ℝ)..s1, w s) + ∫ s in s1..t, w s :=
    (intervalIntegral.integral_add_adjacent_intervals hw1 hw2).symm
  have hq2nn : 0 ≤ ∫ s in s1..t, q s :=
    intervalIntegral.integral_nonneg h1 (fun s hs => hq0 s ⟨h0.trans hs.1, hs.2⟩)
  have hw2nn : 0 ≤ ∫ s in s1..t, w s :=
    intervalIntegral.integral_nonneg h1 (fun s hs => hw0 s ⟨h0.trans hs.1, hs.2⟩)
  have hmain : c * s1 - s1 ^ 2 * (∫ s in (0:ℝ)..s1, w s) ≤ ∫ s in (0:ℝ)..s1, q s := by
    have hint : IntervalIntegrable (fun s => c - s1 ^ 2 * w s) volume 0 s1 :=
      intervalIntegrable_const.sub (hw1.const_mul _)
    have hle := intervalIntegral.integral_mono_on h0 hint hq1 (fun s hs => by
      have hsT : s ∈ Set.Icc 0 t := ⟨hs.1, hs.2.trans h1⟩
      have h2 := (abs_le.1 (hqw s hsT)).1
      have h3 := hw0 s hsT
      have h4 : s ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      show c - s1 ^ 2 * w s ≤ q s
      nlinarith)
    have heq : ∫ s in (0:ℝ)..s1, (c - s1 ^ 2 * w s) =
        c * s1 - s1 ^ 2 * ∫ s in (0:ℝ)..s1, w s := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hw1.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [sub_zero, smul_eq_mul]
      ring
    linarith
  have hsq : s1 ^ 2 * (∫ s in (0:ℝ)..s1, w s) ≤ s1 ^ 2 * (∫ s in (0:ℝ)..t, w s) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s1)
  linarith

theorem pathwise (t c : ℝ) (q w : ℝ → ℝ) (ht : 0 < t) (hc : 0 < c)
    (hq : IntervalIntegrable q volume 0 t)
    (hw : IntervalIntegrable w volume 0 t)
    (hq0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ q s)
    (hw0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ w s)
    (hqw : ∀ s ∈ Set.Icc 0 t, |q s - c| ≤ s ^ 2 * w s) :
    0 < ∫ s in (0:ℝ)..t, q s ∧
      t / (∫ s in (0:ℝ)..t, q s) ≤ 2 / c + 4 * t / c ^ 2 * ∫ s in (0:ℝ)..t, w s := by
  have hW : 0 ≤ ∫ s in (0:ℝ)..t, w s :=
    intervalIntegral.integral_nonneg ht.le (fun s hs => hw0 s hs)
  set W := ∫ s in (0:ℝ)..t, w s with hWdef
  set E := ∫ s in (0:ℝ)..t, q s with hEdef
  have hL := keyL t c q w ht hq hw hq0 hw0 hqw
  have hnn : 0 ≤ 4 * t / c ^ 2 * W := by positivity
  have hc2 : 0 ≤ 2 / c := by positivity
  by_cases hcase : t * W ≤ c / 2
  · have hE : t * c / 2 ≤ E := by
      have := hL t ht.le le_rfl
      nlinarith
    have hEpos : 0 < E := lt_of_lt_of_le (by positivity) hE
    refine ⟨hEpos, ?_⟩
    have h1 : t / E ≤ t / (t * c / 2) :=
      div_le_div_of_nonneg_left ht.le (by positivity) hE
    have h2 : t / (t * c / 2) = 2 / c := by field_simp
    linarith
  · replace hcase := not_le.1 hcase
    have hWpos : 0 < W := by
      by_contra hneg
      have : W = 0 := le_antisymm (not_lt.1 hneg) hW
      rw [this] at hcase
      linarith
    have hs1 : c / (2 * W) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hE : c ^ 2 / (4 * W) ≤ E := by
      have := hL (c / (2 * W)) (by positivity) hs1
      have e : c * (c / (2 * W)) - (c / (2 * W)) ^ 2 * W = c ^ 2 / (4 * W) := by
        field_simp
        ring
      linarith
    have hEpos : 0 < E := lt_of_lt_of_le (by positivity) hE
    refine ⟨hEpos, ?_⟩
    have h1 : t / E ≤ t / (c ^ 2 / (4 * W)) :=
      div_le_div_of_nonneg_left ht.le (by positivity) hE
    have h2 : t / (c ^ 2 / (4 * W)) = 4 * t / c ^ 2 * W := by field_simp
    linarith

end ZetaAux

open OMA.S_mo_126478

theorem OMA.solution : type_of% @OMA.S_mo_126478.main := by
  intro Ω _ P _ σ X x0 t w hσ0 ht hσ _ hq hw hw0 hqw hmeas hWint
  have hc : 0 < (σ x0) ^ 2 := by positivity
  have hc4 : ((σ x0) ^ 2) ^ 2 = (σ x0) ^ 4 := by ring
  have hpath : ∀ ω, 0 < timeEnergy σ X t ω ∧
      t / timeEnergy σ X t ω ≤ 2 / (σ x0) ^ 2 + (4 * t / (σ x0) ^ 4) * timeWeight w t ω := by
    intro ω
    have h := ZetaAux.pathwise t ((σ x0) ^ 2) (fun s => (σ (X s ω)) ^ 2) (fun s => w s ω) ht hc
      (hq ω) (hw ω) (fun s _ => sq_nonneg _) (fun s hs => hw0 ω s hs) (fun s hs => hqw ω s hs)
    rw [hc4] at h
    exact h
  have hG : Integrable (fun ω => 2 / (σ x0) ^ 2 + (4 * t / (σ x0) ^ 4) * timeWeight w t ω) P :=
    (integrable_const _).add (hWint.const_mul _)
  have hint : Integrable (fun ω => t / timeEnergy σ X t ω) P := by
    refine hG.mono' ((measurable_const.div hmeas).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
    intro ω
    have h := hpath ω
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.le h.1.le)]
    exact h.2
  refine ⟨hint, ?_⟩
  calc (∫ ω, t / timeEnergy σ X t ω ∂P)
      ≤ ∫ ω, (2 / (σ x0) ^ 2 + (4 * t / (σ x0) ^ 4) * timeWeight w t ω) ∂P :=
        integral_mono hint hG (fun ω => (hpath ω).2)
    _ = 2 / (σ x0) ^ 2 + (4 * t / (σ x0) ^ 4) * (∫ ω, timeWeight w t ω ∂P) := by
        rw [integral_add (integrable_const _) (hWint.const_mul _), integral_const,
          integral_const_mul]
        simp
