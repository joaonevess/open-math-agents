import OMAStatements.S_mo_414995

open OMA.S_mo_414995

theorem OMA.solution : type_of% @OMA.S_mo_414995.main := by
  have p1 : L ⊆ L' := by
    rintro z ⟨m, n, rfl⟩
    exact ⟨2 * m, n, by push_cast; ring⟩
  have p2 : ∀ α : ℂ, α ∈ EndSet L ↔ ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I := by
    intro α
    constructor
    · intro h
      obtain ⟨m, n, hmn⟩ := h 1 ⟨1, 0, by simp⟩
      exact ⟨m, n, by simpa using hmn⟩
    · rintro ⟨a, b, rfl⟩ z ⟨m, n, rfl⟩
      refine ⟨a * m - b * n, a * n + b * m, ?_⟩
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  have p3 : ∀ α : ℂ, α ∈ EndSet L' ↔ ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by
    intro α
    constructor
    · intro h
      obtain ⟨m, n, hmn⟩ := h 1 ⟨2, 0, by simp⟩
      obtain ⟨m', n', hmn'⟩ := h (1 / 2) ⟨1, 0, by simp⟩
      have hα : α = (m : ℂ) / 2 + (n : ℂ) * Complex.I := by simpa using hmn
      rw [hα] at hmn'
      have hre := congrArg Complex.re hmn'
      have him := congrArg Complex.im hmn'
      simp at hre him
      have h1 : (m : ℝ) = 2 * m' := by linarith
      have h2 : (n : ℝ) = 2 * n' := by linarith
      have h1' : m = 2 * m' := by exact_mod_cast h1
      have h2' : n = 2 * n' := by exact_mod_cast h2
      refine ⟨m', n', ?_⟩
      rw [hα, h1', h2']
      push_cast
      ring
    · rintro ⟨a, b, rfl⟩ z ⟨m, n, rfl⟩
      refine ⟨a * m - 4 * b * n, a * n + b * m, ?_⟩
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  refine ⟨p1, p2, p3, ?_⟩
  intro heq
  have hI : Complex.I ∈ EndSet L := (p2 _).2 ⟨0, 1, by simp⟩
  rw [heq] at hI
  obtain ⟨m, n, hmn⟩ := (p3 _).1 hI
  have him := congrArg Complex.im hmn
  simp at him
  have : (1 : ℝ) = 2 * n := by linarith
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast this
  omega
