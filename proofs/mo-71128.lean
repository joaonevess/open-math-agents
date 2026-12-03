import OMAStatements.S_mo_71128

namespace ZetaAux
open OMA.S_mo_71128

theorem run_append {S Op : Type} (step : S → Op → S) (s : S) (l₁ l₂ : List Op) :
    run step s (l₁ ++ l₂) = run step (run step s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons o l ih => simp only [List.cons_append, run, ih]

theorem time_append {S Op : Type} (step : S → Op → S) (time : S → Op → ℝ) (s : S)
    (l₁ l₂ : List Op) :
    totalTime step time s (l₁ ++ l₂) =
      totalTime step time s l₁ + totalTime step time (run step s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [totalTime, run]
  | cons o l ih => simp only [List.cons_append, totalTime, run, ih]; ring

theorem bound_append {S Op : Type} (step : S → Op → S) (size : S → ℕ) (f : Op → ℕ → ℝ) (s : S)
    (l₁ l₂ : List Op) :
    totalBound step size f s (l₁ ++ l₂) =
      totalBound step size f s l₁ + totalBound step size f (run step s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [totalBound, run]
  | cons o l ih => simp only [List.cons_append, totalBound, run, ih]; ring

theorem sol : ∀ (S Op : Type) (s₀ : S) (step : S → Op → S) (time : S → Op → ℝ) (size : S → ℕ)
      (f : Op → ℕ → ℝ) (C D : ℝ),
      (∀ ops : List Op, totalTime step time s₀ ops ≤ C * totalBound step size f s₀ ops + D) →
      ∃ Φ : S → ℝ, (∀ s, 0 ≤ Φ s) ∧ Φ s₀ ≤ D ∧
        ∀ (ops : List Op) (o : Op),
          time (run step s₀ ops) o + (Φ (step (run step s₀ ops) o) - Φ (run step s₀ ops))
            ≤ C * f o (size (run step s₀ ops)) := by
  intro S Op s₀ step time size f C D h
  let V : S → List Op → ℝ := fun s l => totalTime step time s l - C * totalBound step size f s l
  let Φ : S → ℝ := fun s => sSup (Set.range (V s))
  have hbdd : ∀ ops : List Op, BddAbove (Set.range (V (run step s₀ ops))) := by
    intro ops
    refine ⟨D - V s₀ ops, ?_⟩
    rintro _ ⟨l, rfl⟩
    have h1 := h (ops ++ l)
    rw [time_append, bound_append] at h1
    simp only [V] at *
    nlinarith
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro s
    by_cases hb : BddAbove (Set.range (V s))
    · have h0 : V s [] ≤ Φ s := le_csSup hb ⟨[], rfl⟩
      simpa [V, totalTime, totalBound] using h0
    · simp [Φ, Real.sSup_of_not_bddAbove hb]
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨l, rfl⟩
    have := h l
    simp only [V]
    linarith
  · intro ops o
    have hb := hbdd ops
    have key : Φ (step (run step s₀ ops) o) ≤ Φ (run step s₀ ops) - (time (run step s₀ ops) o - C * f o (size (run step s₀ ops))) := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨l, rfl⟩
      have := le_csSup hb ⟨o :: l, rfl⟩
      simp only [V, totalTime, totalBound] at this ⊢
      linarith
    linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_71128.main := ZetaAux.sol
