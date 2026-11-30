import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2

open Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R2.H1 := by
  intro h ε hε
  set j : ℕ := ⌈3 / ε⌉₊ + 1 with hjdef
  have hj1 : 1 ≤ j := by omega
  have hjε : (3 : ℝ) ≤ (j : ℝ) * ε := by
    have h1 : 3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (j : ℝ) = (⌈3 / ε⌉₊ : ℝ) + 1 := by rw [hjdef]; push_cast; ring
    have h3 : 3 / ε * ε = 3 := by field_simp
    nlinarith
  obtain ⟨X, hX⟩ := h j hj1
  filter_upwards [eventually_ge_atTop (max (X : ℝ) 2)] with x hx n hn H hH
  have hxX : (X : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  set m : ℕ := ⌈x⌉₊ with hmdef
  have hxm : x ≤ (m : ℝ) := Nat.le_ceil x
  have hmx : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hXm : X ≤ m := by
    have : (X : ℝ) ≤ (m : ℝ) := le_trans hxX hxm
    exact_mod_cast this
  have hnm : n < m := by
    have : (n : ℝ) < (m : ℝ) := lt_of_lt_of_le hn hxm
    exact_mod_cast this
  have hjH := hX m hXm n hnm H hH
  set L : ℕ := Nat.log 2 m with hL
  have hm0 : m ≠ 0 := by omega
  have hpow : ((2 : ℕ) ^ L : ℕ) ≤ m := Nat.pow_log_le_self 2 hm0
  have hpowr : (2 : ℝ) ^ L ≤ (m : ℝ) := by exact_mod_cast hpow
  have hlogL : (L : ℝ) * Real.log 2 ≤ Real.log (2 * x) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hlogL
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hl2 := Real.log_two_gt_d9
  have hL3 : (L : ℝ) ≤ 3 * Real.log x := by nlinarith
  have hjHr : (j : ℝ) * (H : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjH
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hlogpos : 0 ≤ Real.log x := by linarith
  by_contra hcon
  push Not at hcon
  nlinarith
