import OMAStatements.S_mo_236244

theorem OMA.solution : type_of% @OMA.S_mo_236244.main := by
  intro q b _ hb x d
  have hx : Int.fract x ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hfl : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  refine ⟨?_, ?_⟩
  · have h := Real.hasSum_ofDigitsTerm_digits (Int.fract x) hb hx
    have e : x - (⌊x⌋ : ℝ) = Int.fract x := by linarith
    rw [e]
    exact h
  · intro N a
    have h1 := Real.sum_ofDigitsTerm_digits_le (b := b) hx N
    have h2 := Real.le_sum_ofDigitsTerm_digits (b := b) hx N
    constructor
    · show (⌊x⌋ : ℝ) + ∑ n ∈ Finset.range N, Real.ofDigitsTerm (Real.digits (Int.fract x) b) n ≤ x
      linarith
    · show x - ((⌊x⌋ : ℝ) + ∑ n ∈ Finset.range N, Real.ofDigitsTerm (Real.digits (Int.fract x) b) n) ≤ ((b : ℝ)⁻¹) ^ N
      linarith
