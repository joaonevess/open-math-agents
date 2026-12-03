import OMAStatements.S_mo_504582

namespace ZetaAux
open OMA.S_mo_504582

lemma chunk0 : ∀ q ∈ Finset.Ico 0 100, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk1 : ∀ q ∈ Finset.Ico 100 200, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk2 : ∀ q ∈ Finset.Ico 200 300, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk3 : ∀ q ∈ Finset.Ico 300 400, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk4 : ∀ q ∈ Finset.Ico 400 500, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk5 : ∀ q ∈ Finset.Ico 500 600, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk6 : ∀ q ∈ Finset.Ico 600 700, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk7 : ∀ q ∈ Finset.Ico 700 800, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk8 : ∀ q ∈ Finset.Ico 800 900, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

lemma chunk9 : ∀ q ∈ Finset.Ico 900 1001, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
    ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  decide +kernel

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_504582.main := by
  have h : ∀ q ∈ Finset.range 1001, (2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1) → q ≠ 71 →
      ((∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2) ↔
        OMA.S_mo_504582.rootCount q = 7) := by
    intro q hq
    rw [Finset.mem_range] at hq
    by_cases h0 : q < 100
    · exact ZetaAux.chunk0 q (Finset.mem_Ico.2 ⟨by omega, h0⟩)
    by_cases h1 : q < 200
    · exact ZetaAux.chunk1 q (Finset.mem_Ico.2 ⟨by omega, h1⟩)
    by_cases h2 : q < 300
    · exact ZetaAux.chunk2 q (Finset.mem_Ico.2 ⟨by omega, h2⟩)
    by_cases h3 : q < 400
    · exact ZetaAux.chunk3 q (Finset.mem_Ico.2 ⟨by omega, h3⟩)
    by_cases h4 : q < 500
    · exact ZetaAux.chunk4 q (Finset.mem_Ico.2 ⟨by omega, h4⟩)
    by_cases h5 : q < 600
    · exact ZetaAux.chunk5 q (Finset.mem_Ico.2 ⟨by omega, h5⟩)
    by_cases h6 : q < 700
    · exact ZetaAux.chunk6 q (Finset.mem_Ico.2 ⟨by omega, h6⟩)
    by_cases h7 : q < 800
    · exact ZetaAux.chunk7 q (Finset.mem_Ico.2 ⟨by omega, h7⟩)
    by_cases h8 : q < 900
    · exact ZetaAux.chunk8 q (Finset.mem_Ico.2 ⟨by omega, h8⟩)
    · exact ZetaAux.chunk9 q (Finset.mem_Ico.2 ⟨by omega, hq⟩)
  intro q hq hp h71
  have hrep : (∃ u v : ℕ, q = u ^ 2 + 71 * v ^ 2) ↔
      ∃ u ∈ Finset.range 32, ∃ v ∈ Finset.range 4, q = u ^ 2 + 71 * v ^ 2 := by
    constructor
    · rintro ⟨u, v, e⟩
      refine ⟨u, ?_, v, ?_, e⟩
      · rw [Finset.mem_range]; nlinarith
      · rw [Finset.mem_range]; nlinarith
    · rintro ⟨u, _, v, _, e⟩
      exact ⟨u, v, e⟩
  rw [hrep]
  exact h q (Finset.mem_range.2 (by omega)) (Nat.prime_def_lt.1 hp) h71
