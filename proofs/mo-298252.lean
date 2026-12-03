import OMAStatements.S_mo_298252

namespace ZetaAux298252

open OMA.S_mo_298252

theorem walk_abs_le (f : Site → ℝ) (k : ℕ) :
    ∀ x : Site, |walk f k x| ≤ walk (fun y => |f y|) k x := by
  induction k with
  | zero => intro x; simp [walk]
  | succ k ih =>
    rintro ⟨a, b⟩
    simp only [walk]
    have h1 := abs_le.mp (ih (a + 1, b))
    have h2 := abs_le.mp (ih (a - 1, b))
    have h3 := abs_le.mp (ih (a, b + 1))
    have h4 := abs_le.mp (ih (a, b - 1))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem walk_nonneg (f : Site → ℝ) (hf : ∀ y, 0 ≤ f y) (k : ℕ) :
    ∀ x : Site, 0 ≤ walk f k x := by
  induction k with
  | zero => intro x; simpa [walk] using hf x
  | succ k ih =>
    rintro ⟨a, b⟩
    simp only [walk]
    have := ih (a + 1, b)
    have := ih (a - 1, b)
    have := ih (a, b + 1)
    have := ih (a, b - 1)
    positivity

theorem walk_le (f : Site → ℝ) (C : ℝ) (hf : ∀ y, f y ≤ C) (k : ℕ) :
    ∀ x : Site, walk f k x ≤ C := by
  induction k with
  | zero => intro x; simpa [walk] using hf x
  | succ k ih =>
    rintro ⟨a, b⟩
    simp only [walk]
    have := ih (a + 1, b)
    have := ih (a - 1, b)
    have := ih (a, b + 1)
    have := ih (a, b - 1)
    linarith

theorem analytic_core (f : Site → ℝ) (x : Site) (R : NNReal) (z : ℂ) (hz : ‖z‖ < (R : ℝ))
    (hs : Summable (fun k : ℕ => walk (fun y => |f y|) k x / k.factorial * (R : ℝ) ^ k)) :
    AnalyticAt ℂ (mean f x) z := by
  let c : ℕ → ℂ := fun k => ((walk f k x / k.factorial : ℝ) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (R : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [c, Complex.norm_real, norm_div, Real.norm_eq_abs, Nat.abs_cast]
    gcongr
    exact walk_abs_le f n x
  have hRpos : (0 : ℝ) < R := lt_of_le_of_lt (norm_nonneg z) hz
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hRpos) hrad
  have hball := p.hasFPowerSeriesOnBall hpos
  have hz' : z ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hrad
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr hz
  have ha : AnalyticAt ℂ p.sum z := hball.analyticAt_of_mem hz'
  have heq : mean f x = fun w => Complex.exp (-w) * p.sum w := by
    funext w
    simp [mean, FormalMultilinearSeries.sum, p, c]
    exact tsum_congr fun k => by ring
  rw [heq]
  exact (analyticAt_id.neg.cexp).mul ha

end ZetaAux298252

theorem OMA.solution : type_of% @OMA.S_mo_298252.main := by
  refine ⟨?_, ?_⟩
  · intro f x R z hz hs
    exact ZetaAux298252.analytic_core f x R z hz hs
  · rintro f ⟨C, hC⟩ x z
    apply ZetaAux298252.analytic_core f x (Real.toNNReal (‖z‖ + 1)) z
    · rw [Real.coe_toNNReal _ (by positivity)]
      linarith
    · have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (0, 0))
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
        ((Real.summable_pow_div_factorial ((Real.toNNReal (‖z‖ + 1) : NNReal) : ℝ)).mul_left C)
      · have := ZetaAux298252.walk_nonneg (fun y => |f y|) (fun y => abs_nonneg _) k x
        positivity
      · calc OMA.S_mo_298252.walk (fun y => |f y|) k x / k.factorial * ((Real.toNNReal (‖z‖ + 1) : NNReal) : ℝ) ^ k
            ≤ C / k.factorial * ((Real.toNNReal (‖z‖ + 1) : NNReal) : ℝ) ^ k := by
              gcongr
              exact ZetaAux298252.walk_le _ C hC k x
          _ = C * (((Real.toNNReal (‖z‖ + 1) : NNReal) : ℝ) ^ k / k.factorial) := by ring
