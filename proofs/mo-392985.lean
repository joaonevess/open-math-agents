import OMAStatements.S_mo_392985

namespace ZetaAux

lemma carry_iff (K N M : ℕ) (hM : 0 < M) (hKN : K ≤ N) :
    N % M < K % M ↔ M ≤ K % M + (N - K) % M := by
  have h1 : K % M < M := Nat.mod_lt _ hM
  have h2 : (N - K) % M < M := Nat.mod_lt _ hM
  have h3 : N % M = (K % M + (N - K) % M) % M := by
    conv_lhs => rw [show N = K + (N - K) by omega]
    exact Nat.add_mod _ _ _
  rw [h3]
  by_cases h : K % M + (N - K) % M < M
  · rw [Nat.mod_eq_of_lt h]
    constructor <;> intro hh <;> omega
  · have h4 : (K % M + (N - K) % M) % M = K % M + (N - K) % M - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h4]
    constructor <;> intro hh <;> omega

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_392985.main := by
  intro q n B hq hB
  have : Fact q.Prime := ⟨hq⟩
  unfold OMA.S_mo_392985.totalDescents OMA.S_mo_392985.totalValuations
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.mp hi
  have hlt : OMA.S_mo_392985.primeAt i < OMA.S_mo_392985.primeAt (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  have hKN : OMA.S_mo_392985.primeAt i - 1 ≤ OMA.S_mo_392985.primeAt (i + 1) - 1 := by omega
  rw [padicValNat_choose hKN (hB i hi'), Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpos : 0 < q ^ m := pow_pos hq.pos m
  have hiff := ZetaAux.carry_iff (OMA.S_mo_392985.primeAt i - 1)
    (OMA.S_mo_392985.primeAt (i + 1) - 1) (q ^ m) hpos hKN
  by_cases h : (OMA.S_mo_392985.primeAt (i + 1) - 1) % q ^ m <
      (OMA.S_mo_392985.primeAt i - 1) % q ^ m
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
