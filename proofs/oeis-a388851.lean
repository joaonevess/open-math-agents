import OMAStatements.S_oeis_a388851

namespace ZetaAux
open OMA.S_oeis_a388851

lemma kf_spec (a : ℕ) :
    0 < kernelFactor a ∧ ∃ z : ℕ, a.factorial * kernelFactor a = z ^ 2 := by
  have hne : {m | 0 < m ∧ ∃ z : ℕ, a.factorial * m = z ^ 2}.Nonempty :=
    ⟨a.factorial, Nat.factorial_pos a, a.factorial, by ring⟩
  exact Nat.sInf_mem hne

lemma contains_of (a c s : ℕ) (ha : 0 < a) (hc : a + 1 < c) (h : a.factorial * c = s ^ 2) :
    contains c := by
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
  refine ⟨a, b, s * b.factorial, ha, by omega, by omega, ?_⟩
  rw [Nat.factorial_succ]
  have e : a.factorial * b.factorial * ((b + 1) * b.factorial)
      = (a.factorial * (b + 1)) * b.factorial ^ 2 := by ring
  rw [e, h]
  ring

lemma contains_of2 (a u v x y : ℕ) (ha : 0 < a) (hf : a.factorial = u * v)
    (h : u * x ^ 2 = v * y ^ 2 + 1) (hc : a + 1 < v * y ^ 2) :
    contains (v * y ^ 2 + 1) := by
  obtain ⟨b, hb⟩ : ∃ b, v * y ^ 2 = b + 1 := ⟨v * y ^ 2 - 1, by omega⟩
  rw [hb] at hc h ⊢
  refine ⟨a, b, u * v * x * y * b.factorial, ha, by omega, by omega, ?_⟩
  rw [Nat.factorial_succ, Nat.factorial_succ, hf, ← h, ← hb]
  ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a388851.main := by
  refine ⟨?_, ?_⟩
  · intro a n ha hlt
    obtain ⟨_, z, hz⟩ := ZetaAux.kf_spec a
    refine ZetaAux.contains_of a _ (z * n) ha hlt ?_
    rw [← mul_assoc, hz]
    ring
  · intro a u v x y ha hf h hc
    exact ZetaAux.contains_of2 a u v x y ha hf h hc
