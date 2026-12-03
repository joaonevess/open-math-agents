import OMAStatements.S_mo_75176

namespace ZetaAux75176

open OMA.S_mo_75176

theorem term_le (m n k : ℕ) :
    Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k ≤ Nat.choose (m + n) (2 * k) * 2 ^ (2 * k) := by
  have h1 : Nat.choose m k * Nat.choose n k ≤ Nat.choose (m + n) (2 * k) := by
    rw [Nat.add_choose_eq]
    have hmem : (k, k) ∈ Finset.HasAntidiagonal.antidiagonal (2 * k) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2)
      (fun _ _ => Nat.zero_le _) hmem
  have h2 : Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow _ _
  exact Nat.mul_le_mul h1 h2

theorem sol : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → hyper3F2 m n ≤ 3 ^ (m + n) := by
  intro m n _ _
  unfold hyper3F2
  calc ∑ k ∈ Finset.range (min m n + 1), Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k
      ≤ ∑ k ∈ Finset.range (min m n + 1), Nat.choose (m + n) (2 * k) * 2 ^ (2 * k) :=
        Finset.sum_le_sum (fun k _ => term_le m n k)
    _ = ∑ j ∈ (Finset.range (min m n + 1)).image (fun k => 2 * k), Nat.choose (m + n) j * 2 ^ j := by
        rw [Finset.sum_image]
        intro a _ b _ h
        simp only at h
        omega
    _ ≤ ∑ j ∈ Finset.range (m + n + 1), Nat.choose (m + n) j * 2 ^ j := by
        apply Finset.sum_le_sum_of_subset
        intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨k, hk, rfl⟩ := hj
        rw [Finset.mem_range] at hk ⊢
        have := min_le_left m n
        have := min_le_right m n
        omega
    _ = 3 ^ (m + n) := by
        have := (add_pow 2 1 (m + n))
        simp only [one_pow, mul_one] at this
        have e : (2 + 1 : ℕ) = 3 := by norm_num
        rw [e] at this
        rw [this]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.cast_id]
        ring

end ZetaAux75176

theorem OMA.solution : type_of% @OMA.S_mo_75176.main := ZetaAux75176.sol
