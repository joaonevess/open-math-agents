import OMAStatements.S_mo_184768

namespace ZetaAux

open Filter Topology

noncomputable def psi (k : ℝ) (x : ℝ) : ℝ := min 1 (max 0 (k * |x| - 1))

theorem psi_cont (k : ℝ) : Continuous (psi k) := by
  unfold psi
  exact continuous_const.min (continuous_const.max ((continuous_const.mul continuous_abs).sub
    continuous_const))

theorem psi_nonneg (k x : ℝ) : 0 ≤ psi k x := by
  unfold psi
  exact le_min zero_le_one (le_max_left _ _)

theorem psi_le_one (k x : ℝ) : psi k x ≤ 1 := min_le_left _ _

theorem psi_zero (k x : ℝ) (hk : 0 < k) (hx : |x| < 1 / k) : psi k x = 0 := by
  unfold psi
  have : k * |x| - 1 < 0 := by
    have := (lt_div_iff₀ hk).1 hx
    linarith
  rw [max_eq_left this.le]
  exact min_eq_right zero_le_one

theorem psi_one (k x : ℝ) (hx : 2 ≤ k * |x|) : psi k x = 1 := by
  unfold psi
  have : 1 ≤ max 0 (k * |x| - 1) := le_max_of_le_right (by linarith)
  exact min_eq_left this

noncomputable def hmap (f g : C(ℝ, ℝ)) (k : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => g x + (f x - g x) * psi k x,
    g.continuous.add ((f.continuous.sub g.continuous).mul (psi_cont k))⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro Φ hΦ hgerm f g hfg
  set h : ℕ → C(ℝ, ℝ) := fun n => ZetaAux.hmap f g ((n : ℝ) + 1) with hh
  have hconst : ∀ n, Φ (h n) = Φ g := by
    intro n
    apply hgerm
    have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ nhds (0 : ℝ) :=
      Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [this] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    show g x + (f x - g x) * ZetaAux.psi _ x = g x
    rw [ZetaAux.psi_zero _ x hk hx]
    ring
  have htend : Filter.Tendsto h Filter.atTop (nhds f) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hd : ContinuousAt (fun x => f x - g x) 0 := (f.continuous.sub g.continuous).continuousAt
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hd ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn x _
    show dist (f x) (g x + (f x - g x) * ZetaAux.psi ((n : ℝ) + 1) x) < ε
    by_cases hx : |x| < δ
    · have h1 := hδ' (x := x) (by rwa [Real.dist_eq, sub_zero])
      rw [hfg, sub_self, Real.dist_eq, sub_zero] at h1
      have p0 := ZetaAux.psi_nonneg ((n : ℝ) + 1) x
      have p1 := ZetaAux.psi_le_one ((n : ℝ) + 1) x
      rw [Real.dist_eq]
      have : f x - (g x + (f x - g x) * ZetaAux.psi ((n : ℝ) + 1) x) =
          (f x - g x) * (1 - ZetaAux.psi ((n : ℝ) + 1) x) := by ring
      rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ZetaAux.psi ((n : ℝ) + 1) x)]
      calc |f x - g x| * (1 - ZetaAux.psi ((n : ℝ) + 1) x) ≤ |f x - g x| * 1 := by
            gcongr; linarith
        _ < ε := by rw [mul_one]; exact h1
    · rw [not_lt] at hx
      have hnδ : 2 < ((n : ℝ) + 1) * δ := by
        have hN' : (N : ℝ) ≤ n := by exact_mod_cast hn
        have : 2 < N * δ := by
          have := (div_lt_iff₀ hδ).1 hN
          linarith
        nlinarith
      have : 2 ≤ ((n : ℝ) + 1) * |x| := by nlinarith
      rw [ZetaAux.psi_one _ x this]
      simpa using hε
  have h2 : Filter.Tendsto (fun n => Φ (h n)) Filter.atTop (nhds (Φ f)) :=
    (hΦ.tendsto f).comp htend
  have h3 : Filter.Tendsto (fun n => Φ (h n)) Filter.atTop (nhds (Φ g)) := by
    simp only [hconst]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h2 h3
