import OMAReductions.R_oeis_a125266_R1

open OMA.S_oeis_a125266

namespace A7A125266

theorem key (k p : ℕ) (hp : p.Prime) (h1 : Nat.nth Nat.Prime k < p) :
    Nat.nth Nat.Prime (k + 1) ≤ p := by
  have hsm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  by_contra hlt
  push_neg at hlt
  have h2 : Nat.count Nat.Prime p < k + 1 := by
    rw [← hc] at hlt
    exact hsm.lt_iff_lt.mp hlt
  have h3 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ≤ Nat.nth Nat.Prime k :=
    hsm.monotone (by omega)
  omega

theorem gap (k : ℕ) :
    ((Finset.range (Nat.nth Nat.Prime (k + 1) + 1)).filter
      (fun m => nextPrime m = Nat.nth Nat.Prime (k + 1))).card =
      Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k := by
  have hP : (Nat.nth Nat.Prime (k + 1)).Prime := Nat.prime_nth_prime _
  have hQ : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime _
  have hQP : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hset : (Finset.range (Nat.nth Nat.Prime (k + 1) + 1)).filter
      (fun m => nextPrime m = Nat.nth Nat.Prime (k + 1)) =
      Finset.Ioc (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hm, hnp⟩
      refine ⟨?_, by omega⟩
      by_contra hle
      push_neg at hle
      have h4 : nextPrime m ≤ Nat.nth Nat.Prime k := Nat.sInf_le ⟨hQ, hle⟩
      omega
    · rintro ⟨hm1, hm2⟩
      refine ⟨by omega, ?_⟩
      show sInf {p : ℕ | p.Prime ∧ m ≤ p} = _
      apply le_antisymm (Nat.sInf_le (show Nat.nth Nat.Prime (k + 1) ∈
        {p : ℕ | p.Prime ∧ m ≤ p} from ⟨hP, hm2⟩))
      apply le_csInf (show Set.Nonempty {p : ℕ | p.Prime ∧ m ≤ p} from
        ⟨Nat.nth Nat.Prime (k + 1), hP, hm2⟩)
      rintro p ⟨hp, hmp⟩
      exact key k p hp (by omega)
  rw [hset, Nat.card_Ioc]

end A7A125266

theorem OMA.solution : OMA.R_oeis_a125266_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  unfold a
  rw [e1, e2]
  exact A7A125266.gap k
