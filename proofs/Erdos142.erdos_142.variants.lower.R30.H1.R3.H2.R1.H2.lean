import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R1

open Erdos142 Real

namespace A9E142Dy

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma term_le {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) ^ s / (n : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) ^ s / (2 : ℝ) ^ (Nat.log 2 n) := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hlog0 : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlogle : log (n:ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    have h3 : log (n:ℝ) < log ((2:ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_lt_log hnR (by exact_mod_cast h2)
    rw [Real.log_pow] at h3
    have hl2 : log 2 < 1 := by
      have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
    have hl2' : 0 < log 2 := Real.log_pos (by norm_num)
    push_cast at h3
    have hj0 : (0:ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpow : log (n:ℝ) ^ s ≤ ((Nat.log 2 n : ℝ) + 1) ^ s :=
    Real.rpow_le_rpow hlog0 hlogle hs.le
  have h1R : (2:ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast h1
  exact div_le_div₀ (by positivity) hpow (by positivity) h1R

end A9E142Dy

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R1.H2 := by
  intro s hs k hk A hA
  classical
  refine ⟨A.sup id + 1, ?_⟩
  have hsplit : ∑ n ∈ A, log (n:ℝ) ^ s / (n:ℝ) =
      ∑ n ∈ A.filter (fun n => 0 < n), log (n:ℝ) ^ s / (n:ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs with h
    · rfl
    · have : n = 0 := by omega
      subst this; simp
  rw [hsplit]
  have hmaps : ∀ n ∈ A.filter (fun n => 0 < n), Nat.log 2 n ∈ Finset.range (A.sup id + 1) := by
    intro n hn
    have hnA : n ∈ A := (Finset.mem_filter.mp hn).1
    have h1 : n ≤ A.sup id := Finset.le_sup (f := id) hnA
    have h2 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro j _
  have hmemF : ∀ n, n ∈ (A.filter (fun n => 0 < n)).filter (fun n => Nat.log 2 n = j) →
      n ∈ A ∧ 0 < n ∧ Nat.log 2 n = j := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2⟩
  have hFsub : (A.filter (fun n => 0 < n)).filter (fun n => Nat.log 2 n = j) ⊆
      Finset.Icc 1 (2 ^ (j+1)) := by
    intro n hn
    obtain ⟨_, hn0, hlog⟩ := hmemF n hn
    have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    rw [hlog] at h2
    simp only [Finset.mem_Icc]; omega
  have hFfree : (((A.filter (fun n => 0 < n)).filter (fun n => Nat.log 2 n = j) : Finset ℕ) :
      Set ℕ).IsAPOfLengthFree k := by
    intro t ht
    apply hA t
    intro x hx
    exact Finset.mem_coe.mpr (hmemF x (Finset.mem_coe.mp (ht hx))).1
  have hcard := A9E142Dy.card_le_r hFsub hFfree
  calc ∑ n ∈ (A.filter (fun n => 0 < n)).filter (fun n => Nat.log 2 n = j),
        log (n:ℝ) ^ s / (n:ℝ)
      ≤ ∑ n ∈ (A.filter (fun n => 0 < n)).filter (fun n => Nat.log 2 n = j),
        ((j:ℝ) + 1) ^ s / (2:ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨_, hn0, hlog⟩ := hmemF n hn
        have := A9E142Dy.term_le hs hn0
        rw [hlog] at this
        exact this
    _ = (((A.filter (fun n => 0 < n)).filter (fun n => Nat.log 2 n = j)).card : ℝ) *
        (((j:ℝ) + 1) ^ s / (2:ℝ) ^ j) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r k (2 ^ (j+1)) : ℝ) * (((j:ℝ) + 1) ^ s / (2:ℝ) ^ j) := by
        gcongr
    _ = ((j:ℝ) + 1) ^ s * (r k (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j := by ring
