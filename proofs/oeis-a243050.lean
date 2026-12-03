import OMAStatements.S_oeis_a243050

namespace ZetaAux
open OMA.S_oeis_a243050

lemma two_le_pow (k : ℕ) : 2 ≤ 2 ^ (2 ^ k) := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

lemma ord2 (k : ℕ) : orderOf (2 : ZMod (fermat k)) = 2 ^ (k + 1) := by
  have h0 : ((2 ^ (2 ^ k) + 1 : ℕ) : ZMod (fermat k)) = 0 := ZMod.natCast_self _
  push_cast at h0
  have hpow : (2 : ZMod (fermat k)) ^ (2 ^ k) = -1 := eq_neg_of_add_eq_zero_left h0
  have : Fact (2 < fermat k) := ⟨by have := two_le_pow k; unfold fermat; omega⟩
  refine orderOf_eq_prime_pow (p := 2) (n := k) ?_ ?_
  · rw [hpow]
    exact ZMod.neg_one_ne_one
  · rw [pow_succ, pow_mul, hpow]
    norm_num

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a243050.main := by
  intro k hnp
  refine ⟨?_, hnp, ?_, ?_⟩
  · have := ZetaAux.two_le_pow k
    unfold OMA.S_oeis_a243050.fermat
    omega
  · unfold OMA.S_oeis_a243050.fermat
    exact (Nat.even_pow.2 ⟨even_two, by positivity⟩).add_one
  · have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    refine ⟨2 ^ k - (k + 1), ?_⟩
    rw [ZetaAux.ord2, ← pow_add, Nat.add_sub_cancel' hk]
    exact Nat.add_sub_cancel _ _
