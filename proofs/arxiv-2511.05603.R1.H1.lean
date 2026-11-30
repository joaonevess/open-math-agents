import OMAReductions.R_arxiv_2511_05603_R1
import Mathlib

/-!
# Finite range of arxiv-2511.05603.R1.H1

Two primes between n^2 and (n+1)^2 for 1 <= n <= 100: a Boolean table, checked by the kernel, gives two
primes in each interval; each is certified by trial division up to 100.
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



def chkA : Bool :=
  (List.range 101).all fun n => decide (n = 0) ||
    (List.range (2 * n + 1)).any fun a => (decide (0 < a) && pb 101 (n * n + a)) &&
      (List.range (2 * n + 1)).any fun b => decide (a < b) && pb 101 (n * n + b)

theorem chkA_true : chkA = true := by decide +kernel

theorem solA : ∀ n : ℕ, 0 < n → n ≤ 100 →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card := by
  intro n h0 h100
  have h := chkA_true
  simp only [chkA, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at h
  rcases h n (by omega) with h | ⟨a, ha, ⟨ha0, hpa⟩, b, hb, hab, hpb⟩
  · omega
  · apply two_le_card_of (a := n * n + a) (b := n * n + b)
    · rw [Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨by nlinarith, by nlinarith⟩, pb_sound hpa⟩
    · rw [Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨by nlinarith, by nlinarith⟩, pb_sound hpb⟩
    · omega

end A5Fin

theorem OMA.solution : OMA.R_arxiv_2511_05603_R1.H1 := A5Fin.solA
