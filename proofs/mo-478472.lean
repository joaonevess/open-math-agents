import OMAStatements.S_mo_478472

namespace ZetaAux
open Polynomial OMA.S_mo_478472

theorem main_aux : ∀ (g : (ZMod 2)[X]) (n : ℕ), n < 2 ^ 64 →
    query g n = X ^ n %ₘ g := by
  intro g n hn
  have key : ∀ p q r s : (ZMod 2)[X], ((((p %ₘ g) * (q %ₘ g)) %ₘ g) * (((r %ₘ g) * (s %ₘ g)) %ₘ g)) %ₘ g = (p * q * (r * s)) %ₘ g := by
    intro p q r s
    rw [← mul_modByMonic p q g, ← mul_modByMonic r s g, ← mul_modByMonic]
  unfold query table
  rw [key, ← pow_add, ← pow_add, ← pow_add]
  congr 2
  simp only [digit]
  show 65536 ^ 0 * (n / 65536 ^ 0 % 65536) + 65536 ^ 1 * (n / 65536 ^ 1 % 65536) + (65536 ^ 2 * (n / 65536 ^ 2 % 65536) + 65536 ^ 3 * (n / 65536 ^ 3 % 65536)) = n
  norm_num
  omega

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_478472.main := ZetaAux.main_aux
