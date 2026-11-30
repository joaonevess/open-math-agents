import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R1

open Mandelbrot ComplexConjugate

namespace A5Mandel

lemma iter_conj (c : ℂ) : ∀ (n : ℕ) (w : ℂ),
    (fun z : ℂ ↦ z ^ 2 + conj c)^[n] (conj w) = conj ((fun z : ℂ ↦ z ^ 2 + c)^[n] w) := by
  intro n
  induction n with
  | zero => intro w; simp
  | succ n ih =>
    intro w
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [map_add, map_pow]

lemma hasDerivAt_iter (c : ℂ) : ∀ (n : ℕ) (w : ℂ),
    HasDerivAt ((fun z : ℂ ↦ z ^ 2 + c)^[n])
      (∏ i ∈ Finset.range n, 2 * (fun z : ℂ ↦ z ^ 2 + c)^[i] w) w := by
  intro n
  induction n with
  | zero => intro w; simpa using hasDerivAt_id w
  | succ n ih =>
    intro w
    have hf : ∀ y : ℂ, HasDerivAt (fun z : ℂ ↦ z ^ 2 + c) (2 * y) y := by
      intro y
      simpa using ((hasDerivAt_pow 2 y).add_const c)
    rw [Function.iterate_succ', Finset.prod_range_succ]
    exact ((hf ((fun z : ℂ ↦ z ^ 2 + c)^[n] w)).comp w (ih w)).congr_deriv (by ring)

lemma conj_cycle {c : ℂ} {m : ℕ} {z : ℂ} (h : IsAttractingCycle (fun w ↦ w ^ 2 + c) m z) :
    IsAttractingCycle (fun w ↦ w ^ 2 + conj c) m (conj z) := by
  obtain ⟨hm, hper, _, hder⟩ := h
  refine ⟨hm, ?_, (hasDerivAt_iter (conj c) m (conj z)).differentiableAt, ?_⟩
  · unfold Function.IsPeriodicPt Function.IsFixedPt at hper ⊢
    rw [iter_conj, hper]
  · rw [(hasDerivAt_iter (conj c) m (conj z)).deriv]
    rw [(hasDerivAt_iter c m z).deriv] at hder
    have : (∏ i ∈ Finset.range m, 2 * (fun w : ℂ ↦ w ^ 2 + conj c)^[i] (conj z)) =
        conj (∏ i ∈ Finset.range m, 2 * (fun w : ℂ ↦ w ^ 2 + c)^[i] z) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [iter_conj, map_mul, map_ofNat]
    rw [this, Complex.norm_conj]
    exact hder

lemma conj_mem {c : ℂ} (hc : c ∈ mandelbrotSet) : conj c ∈ mandelbrotSet := by
  rw [mandelbrotSet_eq] at hc ⊢
  intro k
  have h := hc k
  have := iter_conj c k 0
  rw [map_zero] at this
  rw [this, Complex.norm_conj]
  exact h

lemma norm_le_two {c : ℂ} (hc : c ∈ mandelbrotSet) : ‖c‖ ≤ 2 := by
  rw [mandelbrotSet_eq] at hc
  simpa using hc 1

lemma cardioid {μ : ℂ} (hμ : ‖μ‖ < 1) :
    IsAttractingCycle (fun z ↦ z ^ 2 + (μ / 2 - μ ^ 2 / 4)) 1 (μ / 2) := by
  refine ⟨one_pos, ?_, (hasDerivAt_iter _ 1 _).differentiableAt, ?_⟩
  · unfold Function.IsPeriodicPt Function.IsFixedPt
    simp only [Function.iterate_one]
    ring
  · rw [(hasDerivAt_iter _ 1 _).deriv]
    have key : (∏ i ∈ Finset.range 1,
        2 * (fun z : ℂ ↦ z ^ 2 + (μ / 2 - μ ^ 2 / 4))^[i] (μ / 2)) = μ := by
      simp <;> ring
    rw [key]
    exact hμ

lemma bulb {c : ℂ} (hc : ‖c + 1‖ < 1 / 4) :
    ∃ z, IsAttractingCycle (fun z ↦ z ^ 2 + c) 2 z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 - 4 * c)
  have hc' : c = -(3 + s * s) / 4 := by linear_combination (-1 / 4 : ℂ) * hs
  subst hc'
  refine ⟨(-1 + s) / 2, two_pos, ?_, (hasDerivAt_iter _ 2 _).differentiableAt, ?_⟩
  · unfold Function.IsPeriodicPt Function.IsFixedPt
    simp [Function.iterate_succ]
    ring
  · rw [(hasDerivAt_iter _ 2 _).deriv]
    have key : (∏ i ∈ Finset.range 2,
        2 * (fun z : ℂ ↦ z ^ 2 + -(3 + s * s) / 4)^[i] ((-1 + s) / 2)) =
        4 * (-(3 + s * s) / 4 + 1) := by
      simp [Finset.prod_range_succ] <;> ring
    rw [key, norm_mul]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    linarith

end A5Mandel

open A5Mandel

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R1.H1 := by
  intro h c hc
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hcard : ∃ μ : ℂ, ‖μ‖ < 1 ∧ c = μ / 2 - μ ^ 2 / 4
  · obtain ⟨μ, hμ, rfl⟩ := hcard
    exact ⟨_, ⟨1, μ / 2, cardioid hμ⟩, by simpa using hε⟩
  push Not at hcard
  by_cases hb : ‖c + 1‖ < 1 / 4
  · obtain ⟨z, hz⟩ := bulb hb
    exact ⟨c, ⟨2, z, hz⟩, by simpa using hε⟩
  by_cases him : 0 ≤ c.im
  · obtain ⟨c', hc', m, z, hz⟩ := h c hc him (norm_le_two hc)
      (fun μ hμ heq => hcard μ hμ heq) hb ε hε
    refine ⟨c', ⟨m, z, hz⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact hc'
  · push Not at him
    have hd : conj c ∈ mandelbrotSet := conj_mem hc
    have hdim : 0 ≤ (conj c).im := by
      rw [Complex.conj_im]; linarith
    have hdcard : ∀ μ : ℂ, ‖μ‖ < 1 → conj c ≠ μ / 2 - μ ^ 2 / 4 := by
      intro μ hμ heq
      apply hcard (conj μ) (by rwa [Complex.norm_conj])
      have := congrArg conj heq
      rw [Complex.conj_conj] at this
      rw [this]
      simp [map_sub, map_div₀, map_pow, map_ofNat]
    have hdb : ¬ ‖conj c + 1‖ < 1 / 4 := by
      have : conj c + 1 = conj (c + 1) := by simp
      rw [this, Complex.norm_conj]
      exact hb
    obtain ⟨c', hc', m, z, hz⟩ := h (conj c) hd hdim (by rw [Complex.norm_conj]; exact norm_le_two hc)
      hdcard hdb ε hε
    refine ⟨conj c', ⟨m, conj z, conj_cycle hz⟩, ?_⟩
    rw [dist_eq_norm]
    have : c - conj c' = conj (conj c - c') := by simp
    rw [this, Complex.norm_conj, norm_sub_rev]
    exact hc'
