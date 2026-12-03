import OMAStatements.S_mo_448902


namespace ZA448902

lemma pow_diff {K : Type*} [NormedField K] (a b : K) (L : ℝ) (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L)
    (m : ℕ) : ‖a ^ (m + 1) - b ^ (m + 1)‖ ≤ ((m : ℝ) + 1) * L ^ m * ‖a - b‖ := by
  have hL : 0 ≤ L := le_trans (norm_nonneg _) ha
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a ^ (m + 1 + 1) - b ^ (m + 1 + 1) =
        a * (a ^ (m + 1) - b ^ (m + 1)) + b ^ (m + 1) * (a - b) := by ring
    rw [e]
    have h1 : ‖a * (a ^ (m + 1) - b ^ (m + 1))‖ ≤ L * (((m : ℝ) + 1) * L ^ m * ‖a - b‖) := by
      rw [norm_mul]
      exact mul_le_mul ha ih (norm_nonneg _) hL
    have h2 : ‖b ^ (m + 1) * (a - b)‖ ≤ L ^ (m + 1) * ‖a - b‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _)
    calc _ ≤ ‖a * (a ^ (m + 1) - b ^ (m + 1))‖ + ‖b ^ (m + 1) * (a - b)‖ := norm_add_le _ _
      _ ≤ L * (((m : ℝ) + 1) * L ^ m * ‖a - b‖) + L ^ (m + 1) * ‖a - b‖ := add_le_add h1 h2
      _ = (((m + 1 : ℕ) : ℝ) + 1) * L ^ (m + 1) * ‖a - b‖ := by push_cast; ring

end ZA448902

open ZA448902 OMA.S_mo_448902 in
theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- a bound for f
  obtain ⟨p0, q0, hq0, ⟨C0, hC0⟩, hclose0⟩ := hf 1 one_pos
  set M : ℝ := max C0 0 + 1 with hM
  have hfM : ∀ x ∈ D, ‖f x‖ ≤ M := by
    intro x hx
    have h1 : ‖f x‖ ≤ ‖p0.eval x / q0.eval x‖ + ‖f x - p0.eval x / q0.eval x‖ := by
      calc ‖f x‖ = ‖(f x - p0.eval x / q0.eval x) + p0.eval x / q0.eval x‖ := by congr 1; ring
        _ ≤ _ := by rw [add_comm]; exact norm_add_le _ _
    have h2 := hC0 x hx
    have h3 := hclose0 x hx
    have : C0 ≤ max C0 0 := le_max_left _ _
    linarith
  have hMpos : 0 < M := by have := le_max_right C0 0; linarith
  set K1 : ℝ := M + 1 with hK1
  have hK1pos : 0 < K1 := by linarith
  intro ε hε
  have hcoef : 0 < ((m : ℝ) + 1) * K1 ^ m := by positivity
  set δ : ℝ := min 1 (ε / (((m : ℝ) + 1) * K1 ^ m)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε hcoef)
  obtain ⟨p, q, hq, ⟨C, hC⟩, hclose⟩ := hf δ hδpos
  have hrK : ∀ x ∈ D, ‖p.eval x / q.eval x‖ ≤ K1 := by
    intro x hx
    have h1 : ‖p.eval x / q.eval x‖ ≤ ‖f x‖ + ‖f x - p.eval x / q.eval x‖ := by
      calc ‖p.eval x / q.eval x‖ = ‖f x - (f x - p.eval x / q.eval x)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h2 := hfM x hx
    have h3 := hclose x hx
    have : δ ≤ 1 := min_le_left _ _
    linarith
  refine ⟨p ^ (m + 1), q ^ (m + 1), ?_, ⟨K1 ^ (m + 1), ?_⟩, ?_⟩
  · intro x hx
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hq x hx)
  · intro x hx
    show ‖Polynomial.eval x (p ^ (m + 1)) / Polynomial.eval x (q ^ (m + 1))‖ ≤ _
    rw [Polynomial.eval_pow, Polynomial.eval_pow, ← div_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hrK x hx) _
  · intro x hx
    rw [Polynomial.eval_pow, Polynomial.eval_pow, ← div_pow]
    have hd := pow_diff (f x) (p.eval x / q.eval x) K1 ((hfM x hx).trans (by linarith)) (hrK x hx) m
    have h3 := hclose x hx
    have h4 : δ ≤ ε / (((m : ℝ) + 1) * K1 ^ m) := min_le_right _ _
    have h5 : ((m : ℝ) + 1) * K1 ^ m * δ ≤ ε := by
      rw [le_div_iff₀ hcoef] at h4
      linarith
    calc _ ≤ ((m : ℝ) + 1) * K1 ^ m * ‖f x - p.eval x / q.eval x‖ := hd
      _ < ((m : ℝ) + 1) * K1 ^ m * δ := mul_lt_mul_of_pos_left h3 hcoef
      _ ≤ ε := h5
