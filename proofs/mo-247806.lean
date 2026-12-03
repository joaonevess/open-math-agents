import OMAStatements.S_mo_247806

theorem OMA.solution : type_of% @OMA.S_mo_247806.main := by
  intro s hs
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  set f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s with hf
  have hsum : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_cpow hs
  set P : Set ℕ := {p | p.Prime} with hP
  set C : Set ℕ := {n | 1 < n ∧ ¬ n.Prime} with hC
  have e1 : (∑' n : {n : ℕ // 1 < n ∧ ¬ n.Prime}, f n) = ∑' n, C.indicator f n := tsum_subtype C f
  have e2 : (∑' p : {p : ℕ // p.Prime}, f p) = ∑' n, P.indicator f n := tsum_subtype P f
  have e3 : ∑' n, ({1} : Set ℕ).indicator f n = 1 := by
    rw [tsum_eq_single 1]
    · simp [hf]
    · intro b hb
      exact Set.indicator_of_notMem (by simpa using hb) _
  have hpt : ∀ n, f n = P.indicator f n + C.indicator f n + ({1} : Set ℕ).indicator f n := by
    intro n
    by_cases h0 : n = 0
    · subst h0
      have h4 : (0 : ℕ) ∉ P := by simpa [hP] using Nat.not_prime_zero
      have h2 : (0 : ℕ) ∉ C := by simp [hC]
      have h3 : (0 : ℕ) ∉ ({1} : Set ℕ) := by simp
      rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
      simp [hf, Complex.zero_cpow hs0]
    by_cases h1 : n = 1
    · subst h1
      have h4 : (1 : ℕ) ∉ P := by simpa [hP] using Nat.not_prime_one
      have h2 : (1 : ℕ) ∉ C := by simp [hC]
      rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem h2,
        Set.indicator_of_mem (by simp)]
      simp
    by_cases hp : n.Prime
    · have h2 : n ∉ C := by simp [hC, hp]
      have h3 : n ∉ ({1} : Set ℕ) := by simpa using h1
      rw [Set.indicator_of_mem (by simpa [hP] using hp), Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h3]
      simp
    · have h2 : n ∈ C := ⟨by omega, hp⟩
      have h3 : n ∉ ({1} : Set ℕ) := by simpa using h1
      have h4 : n ∉ P := by simpa [hP] using hp
      rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h4, Set.indicator_of_notMem h3]
      simp
  rw [hz, e1, e2]
  have hP' : Summable (P.indicator f) := hsum.indicator P
  have hC' : Summable (C.indicator f) := hsum.indicator C
  have h1' : Summable (({1} : Set ℕ).indicator f) := hsum.indicator _
  calc 1 + ∑' n, C.indicator f n + ∑' n, P.indicator f n
      = ∑' n, ({1} : Set ℕ).indicator f n + ∑' n, C.indicator f n + ∑' n, P.indicator f n := by
        rw [e3]
    _ = ∑' n, (P.indicator f n + C.indicator f n + ({1} : Set ℕ).indicator f n) := by
        rw [Summable.tsum_add (hP'.add hC') h1', Summable.tsum_add hP' hC']
        ring
    _ = ∑' n, f n := tsum_congr (fun n => (hpt n).symm)
