import OMAReductions.R_oeis_a248008_R2

namespace A8A248008
open ArithmeticFunction

theorem gen : ∀ n D : ℕ, n < D → Nat.Coprime D n → D ∣ sigma 1 n →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  intro n D hnD hcop hdvd
  refine ⟨D - n, by omega, ?_⟩
  have hc : Nat.Coprime (D - n) n := (Nat.coprime_sub_self_left hnD.le).mpr hcop
  rw [Nat.sub_add_cancel hnD.le, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]
  exact Dvd.dvd.mul_left hdvd _

end A8A248008

theorem OMA.solution : OMA.R_oeis_a248008_R2.H1 := A8A248008.gen
