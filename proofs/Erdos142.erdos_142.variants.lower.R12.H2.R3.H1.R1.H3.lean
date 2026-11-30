import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1

open Erdos142 Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1.H3 := by
  classical
  intro k A hA w b hw0 hb hwb hsum
  -- shell bound for each nonzero element
  have hshell : ∀ n ∈ A, w n ≤ if n = 0 then 0 else b (Nat.log 2 n) := by
    intro n _
    split_ifs with h
    · simp [h, hw0]
    · exact hwb _ _ (Nat.pow_log_le_self 2 h) (Nat.lt_pow_succ_log_self (by norm_num) n)
  have hstep1 : ∑ n ∈ A, w n ≤ ∑ n ∈ A.filter (· ≠ 0), b (Nat.log 2 n) := by
    calc ∑ n ∈ A, w n ≤ ∑ n ∈ A, (if n = 0 then 0 else b (Nat.log 2 n)) :=
          Finset.sum_le_sum hshell
      _ = ∑ n ∈ A.filter (· ≠ 0), b (Nat.log 2 n) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases h : n = 0 <;> simp [h]
  set A' := A.filter (· ≠ 0) with hA'
  have hcomp : ∑ n ∈ A', b (Nat.log 2 n) =
      ∑ j ∈ A'.image (Nat.log 2), (A'.filter (fun n => Nat.log 2 n = j)).card • b j :=
    Finset.sum_comp b (Nat.log 2)
  -- card of each shell is bounded by r
  have hcard : ∀ j, ((A'.filter (fun n => Nat.log 2 n = j)).card : ℝ) ≤ (r k (2 ^ (j + 1)) : ℝ) := by
    intro j
    have hsub : A'.filter (fun n => Nat.log 2 n = j) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
      intro n hn
      simp only [hA', Finset.mem_filter] at hn
      obtain ⟨⟨_, hn0⟩, hlog⟩ := hn
      simp only [Finset.mem_Icc]
      refine ⟨Nat.one_le_iff_ne_zero.2 hn0, ?_⟩
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
      rw [hlog] at this
      exact this.le
    have hfree : ((A'.filter (fun n => Nat.log 2 n = j) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
      intro t ht htAP
      apply hA t _ htAP
      intro x hx
      have := ht hx
      simp only [Finset.coe_filter,  hA', Finset.mem_filter] at this
      exact this.1.1
    have hbdd : BddAbove {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 (2 ^ (j + 1))),
        ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
      refine ⟨2 ^ (j + 1), ?_⟩
      rintro x ⟨S, hS, _, rfl⟩
      simpa using Finset.card_le_card hS
    have : (A'.filter (fun n => Nat.log 2 n = j)).card ≤ r k (2 ^ (j + 1)) := by
      unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
      exact le_csSup hbdd ⟨_, hsub, hfree, rfl⟩
    exact_mod_cast this
  have hstep2 : ∑ j ∈ A'.image (Nat.log 2), (A'.filter (fun n => Nat.log 2 n = j)).card • b j ≤
      ∑ j ∈ A'.image (Nat.log 2), b j * (r k (2 ^ (j + 1)) : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hcard j) (hb j)
  have hstep3 : ∑ j ∈ A'.image (Nat.log 2), b j * (r k (2 ^ (j + 1)) : ℝ) ≤
      ∑' j, b j * (r k (2 ^ (j + 1)) : ℝ) :=
    Summable.sum_le_tsum _ (fun j _ => mul_nonneg (hb j) (Nat.cast_nonneg _)) hsum
  linarith
