import OMAReductions.R_mo_258197_R1
import Mathlib

/-!
# Finite range of mo-258197.R1.H1

For 2 <= n <= 100 at least two of n^2 - n + 1 + 2i (i < n) are prime: a Boolean table, checked by the
kernel, gives two such i for each n; each value is certified by trial division up to 100.
-/

namespace A5Fin

/-- Sound trial division: `m ≥ 2`, `m < K²` and no `d ∈ [2, K)` divides `m`. -/
def pb (K m : ℕ) : Bool :=
  decide (2 ≤ m) && decide (m < K * K) && (List.range K).all fun d => decide (d < 2) || decide (m < d * d) || m % d != 0

theorem pb_sound {K m : ℕ} (h : pb K m = true) : m.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hK⟩, hall⟩ := h
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hnp : ¬ m.Prime := fun hp => hne hp.minFac_eq
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hlt : m.minFac < K := by
    by_contra hge
    rw [not_lt] at hge
    have : K * K ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hge hge
    omega
  rcases hall _ hlt with (h | h) | h
  · exact absurd hp.two_le (by omega)
  · rw [sq] at hsq; omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

theorem two_le_card_of {s : Finset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    2 ≤ s.card := by
  have : ({a, b} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({a, b} : Finset ℕ).card := (Finset.card_pair hab).symm
    _ ≤ s.card := Finset.card_le_card this



def chkB : Bool :=
  (List.range 101).all fun n => decide (n < 2) ||
    (List.range n).any fun a => pb 101 (n ^ 2 - n + 1 + 2 * a) &&
      (List.range n).any fun b => decide (a < b) && pb 101 (n ^ 2 - n + 1 + 2 * b)

theorem chkB_true : chkB = true := by decide +kernel

theorem solB : ∀ n : ℕ, 2 ≤ n → n ≤ 100 →
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card := by
  intro n h2 h100
  have h := chkB_true
  simp only [chkB, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at h
  rcases h n (by omega) with h | ⟨a, ha, hpa, b, hb, hab, hpb⟩
  · omega
  · apply two_le_card_of (a := a) (b := b)
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨ha, pb_sound hpa⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hb, pb_sound hpb⟩
    · omega

end A5Fin

theorem OMA.solution : OMA.R_mo_258197_R1.H1 := A5Fin.solB
