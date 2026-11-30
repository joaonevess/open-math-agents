import OMAReductions.R_OeisA38771_conjecture1_R2
import Mathlib

namespace A5A38771

open Filter Topology

theorem bridge (a q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (h1 : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N,
      k * q n ^ 2 ≤ (k + 1) * a n ∧ k * a n ≤ (2 * k + 1) * q n ^ 2)
    (h2 : ∀ k : ℕ, 0 < k → ∀ N : ℕ, ∃ n ≥ N, k * a n ≤ (k + 1) * q n ^ 2)
    (h3 : ∀ k : ℕ, 0 < k → ∀ N : ℕ, ∃ n ≥ N, (2 * k + 1) * q n ^ 2 ≤ (k + 1) * a n) :
    liminf (fun n => (a n : ℝ) / ((q n : ℝ)) ^ 2) atTop = 1 ∧
      limsup (fun n => (a n : ℝ) / ((q n : ℝ)) ^ 2) atTop = 2 := by
  set seq : ℕ → ℝ := fun n => (a n : ℝ) / ((q n : ℝ)) ^ 2 with hseq
  have hpos : ∀ n, (0:ℝ) < (q n : ℝ) ^ 2 := fun n => by
    have := hq n
    positivity
  have ev : ∀ k : ℕ, 0 < k →
      ∀ᶠ n in atTop, (k:ℝ) / (k + 1) ≤ seq n ∧ seq n ≤ (2 * k + 1) / k := by
    intro k hk
    obtain ⟨N, hN⟩ := h1 k hk
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨A, B⟩ := hN n hn
    have A' : (k:ℝ) * (q n:ℝ) ^ 2 ≤ (k + 1) * a n := by exact_mod_cast A
    have B' : (k:ℝ) * a n ≤ (2 * k + 1) * (q n:ℝ) ^ 2 := by exact_mod_cast B
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    constructor
    · rw [hseq, div_le_div_iff₀ (by positivity) (hpos n)]
      linarith
    · rw [hseq, div_le_div_iff₀ (hpos n) hk']
      linarith
  have fr1 : ∀ k : ℕ, 0 < k → ∃ᶠ n in atTop, seq n ≤ (k + 1) / k := by
    intro k hk
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, h⟩ := h2 k hk N
    refine ⟨n, hn, ?_⟩
    have h' : (k:ℝ) * a n ≤ (k + 1) * (q n:ℝ) ^ 2 := by exact_mod_cast h
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rw [hseq, div_le_div_iff₀ (hpos n) hk']
    linarith
  have fr2 : ∀ k : ℕ, 0 < k → ∃ᶠ n in atTop, (2 * k + 1) / (k + 1) ≤ seq n := by
    intro k hk
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, h⟩ := h3 k hk N
    refine ⟨n, hn, ?_⟩
    have h' : (2 * k + 1 : ℝ) * (q n:ℝ) ^ 2 ≤ (k + 1) * a n := by exact_mod_cast h
    rw [hseq, div_le_div_iff₀ (by positivity) (hpos n)]
    linarith
  have hlow : ∀ᶠ n in atTop, (0:ℝ) ≤ seq n := Eventually.of_forall fun n => by
    rw [hseq]
    positivity
  have hup : ∀ᶠ n in atTop, seq n ≤ 3 := by
    filter_upwards [ev 1 one_pos] with n hn
    norm_num at hn
    linarith [hn.2]
  have bdd_le : IsBoundedUnder (· ≤ ·) atTop seq := isBoundedUnder_of_eventually_le hup
  have bdd_ge : IsBoundedUnder (· ≥ ·) atTop seq := isBoundedUnder_of_eventually_ge hlow
  have cob_le : IsCoboundedUnder (· ≤ ·) atTop seq :=
    isCoboundedUnder_le_of_eventually_le atTop hlow
  have cob_ge : IsCoboundedUnder (· ≥ ·) atTop seq :=
    isCoboundedUnder_ge_of_eventually_le atTop hup
  have L1 : ∀ k : ℕ, 0 < k → (k:ℝ) / (k + 1) ≤ liminf seq atTop := fun k hk =>
    le_liminf_of_le cob_ge ((ev k hk).mono fun n h => h.1)
  have L2 : ∀ k : ℕ, 0 < k → liminf seq atTop ≤ (k + 1) / k := fun k hk =>
    liminf_le_of_frequently_le (fr1 k hk) bdd_ge
  have U1 : ∀ k : ℕ, 0 < k → limsup seq atTop ≤ (2 * k + 1) / k := fun k hk =>
    limsup_le_of_le cob_le ((ev k hk).mono fun n h => h.2)
  have U2 : ∀ k : ℕ, 0 < k → (2 * k + 1) / (k + 1) ≤ limsup seq atTop := fun k hk =>
    le_limsup_of_frequently_le (fr2 k hk) bdd_le
  have key : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 / ((n:ℝ) + 1) < ε := fun ε hε =>
    exists_nat_one_div_lt hε
  have e1 : ∀ n : ℕ, ((n:ℝ) + 1 + 1) / ((n:ℝ) + 1) = 1 + 1 / ((n:ℝ) + 1) := by
    intro n
    have hx : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [add_div, div_self (ne_of_gt hx)]
  have e2 : ∀ n : ℕ, ((n:ℝ) + 1) / ((n:ℝ) + 1 + 1) = 1 - 1 / ((n:ℝ) + 1 + 1) := by
    intro n
    have hx : (0:ℝ) < (n:ℝ) + 1 + 1 := by positivity
    rw [eq_sub_iff_add_eq, ← add_div, div_self (ne_of_gt hx)]
  have e3 : ∀ n : ℕ, (2 * ((n:ℝ) + 1) + 1) / ((n:ℝ) + 1) = 2 + 1 / ((n:ℝ) + 1) := by
    intro n
    have hx : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [add_div, mul_div_assoc, div_self (ne_of_gt hx), mul_one]
  have e4 : ∀ n : ℕ, (2 * ((n:ℝ) + 1) + 1) / ((n:ℝ) + 1 + 1) = 2 - 1 / ((n:ℝ) + 1 + 1) := by
    intro n
    have hx : (0:ℝ) < (n:ℝ) + 1 + 1 := by positivity
    rw [eq_sub_iff_add_eq, ← add_div,
      show 2 * ((n:ℝ) + 1) + 1 + 1 = 2 * ((n:ℝ) + 1 + 1) by ring, mul_div_assoc,
      div_self (ne_of_gt hx), mul_one]
  have e5 : ∀ n : ℕ, 1 / ((n:ℝ) + 1 + 1) ≤ 1 / ((n:ℝ) + 1) := fun n =>
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨n, hn⟩ := key ε hε
    have := L2 (n + 1) (by omega)
    push_cast at this
    rw [e1] at this
    linarith
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨n, hn⟩ := key ε hε
    have := L1 (n + 1) (by omega)
    push_cast at this
    rw [e2] at this
    linarith [e5 n]
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨n, hn⟩ := key ε hε
    have := U1 (n + 1) (by omega)
    push_cast at this
    rw [e3] at this
    linarith
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨n, hn⟩ := key ε hε
    have := U2 (n + 1) (by omega)
    push_cast at this
    rw [e4] at this
    linarith [e5 n]

end A5A38771

theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R2.H1 := by
  rintro ⟨h1, h2, h3⟩
  intro p_next_sq seq
  exact A5A38771.bridge OeisA38771.a (Nat.nth Nat.Prime)
    (fun n => (Nat.prime_nth_prime n).pos) h1 h2 h3
