import OMAReductions.R_oeis_a331272_R1

namespace A8A331272

open OMA.S_oeis_a331272

theorem small : ∀ m < 31, 2 ≤ m → ∃ k < 29, T m k < m := by
  decide +kernel

end A8A331272

theorem OMA.solution : OMA.R_oeis_a331272_R1.H1 := by
  intro m h1 h2
  obtain ⟨k, hk, h⟩ := A8A331272.small m (by omega) h1
  exact ⟨k, by omega, h⟩
