import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

namespace A5YM

theorem n_pos (g : GaugeGroup) (hs : g.IsSimple) : 1 ≤ g.n := by
  by_contra hn
  have hn0 : g.n = 0 := by omega
  obtain ⟨⟨X, _, Y, _, hXY⟩, _⟩ := hs
  apply hXY
  have hsub : ∀ a b : Fin (g.n + 1), a = b := fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)
  ext i j
  rw [hsub j i, Matrix.zero_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    sub_eq_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [hsub k i]
  ring

end A5YM

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro h g hs
  obtain ⟨C, hreg, order, hmono, T, hprop, hcurv, hstress, k, m, hk, hm⟩ :=
    h g (A5YM.n_pos g hs) hs
  refine ⟨C, hreg, order, hmono, T, hprop, hcurv, hstress, 1 / ((k : ℝ) + 1), (m : ℝ) + 1,
    by positivity, by positivity, hk, hm⟩
