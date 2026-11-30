import OMAReductions.R_oeis_a373323_R1
import Mathlib

/-!
The candidate set of `next l` is never empty, for any list `l`: take a prime `q` above the sum of
`l` and above `i * j`. Both `primorial (q - 1)` and `primorial (q - 1) * q` exceed every entry of
`l`, give `i * j * k` a primorial kernel, and their numbers of distinct prime factors differ by one,
so one of them meets the omega condition. Hence `sInf` lies in the set.
-/

namespace A8A373323

open OMA.S_oeis_a373323

lemma kernel_ok (M q f : ℕ) (hq : q.Prime) (hMq : M < q) (hf : f = 1 ∨ f = q) :
    PrimorialKernel (M * (primorial (q - 1) * f)) := by
  intro p r hp hr hpr hrx
  by_cases hpq : p ≤ q - 1
  · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right ((hp.dvd_primorial_iff).2 hpq) _) _
  · rcases hr.dvd_mul.1 hrx with h | h
    · rcases Nat.eq_zero_or_pos M with h0 | h0
      · simp [h0]
      · have := Nat.le_of_dvd h0 h
        omega
    · rcases hr.dvd_mul.1 h with h' | h'
      · have := (hr.dvd_primorial_iff).1 h'
        omega
      · rcases hf with rfl | rfl
        · exact absurd (Nat.dvd_one.1 h') hr.one_lt.ne'
        · have hrq : r = f := (Nat.prime_dvd_prime_iff_eq hr hq).1 h'
          have hpf : p = f := by omega
          rw [hpf]
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_refl f) _) _

lemma omega_mul (P q : ℕ) (hP : 0 < P) (hq : q.Prime) (hqP : ¬ q ∣ P) :
    omega (P * q) = omega P + 1 := by
  unfold omega
  rw [Nat.primeFactors_mul hP.ne' hq.ne_zero, hq.primeFactors, Finset.union_comm,
    Finset.singleton_union, Finset.card_insert_of_notMem]
  intro hmem
  exact hqP (Nat.dvd_of_mem_primeFactors hmem)

lemma nonempty (l : List ℕ) : ∃ k, 0 < k ∧ k ∉ l ∧
    (omega (l.getD 1 0) = omega (l.getD 0 0) → omega k ≠ omega (l.getD 0 0)) ∧
    PrimorialKernel (l.getD 1 0 * l.getD 0 0 * k) := by
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (l.sum + l.getD 1 0 * l.getD 0 0 + 3)
  have hP : 0 < primorial (q - 1) := primorial_pos _
  have hPq : q - 1 ≤ primorial (q - 1) := le_primorial_self
  have hqP : ¬ q ∣ primorial (q - 1) := fun h => by
    have := (hq.dvd_primorial_iff).1 h
    omega
  have hom := omega_mul (primorial (q - 1)) q hP hq hqP
  have hnot : ∀ f, (f = 1 ∨ f = q) → primorial (q - 1) * f ∉ l := by
    intro f hf hmem
    have h1 := List.le_sum_of_mem hmem
    have h2 : primorial (q - 1) ≤ primorial (q - 1) * f := by
      rcases hf with rfl | rfl
      · omega
      · exact Nat.le_mul_of_pos_right _ hq.pos
    omega
  have hM : l.getD 1 0 * l.getD 0 0 < q := by omega
  by_cases hw : omega (primorial (q - 1)) = omega (l.getD 0 0)
  · refine ⟨primorial (q - 1) * q, Nat.mul_pos hP hq.pos, hnot q (Or.inr rfl),
      fun _ => by omega, ?_⟩
    exact kernel_ok _ q q hq hM (Or.inr rfl)
  · refine ⟨primorial (q - 1) * 1, by omega, hnot 1 (Or.inl rfl),
      fun _ => by rw [mul_one]; exact hw, ?_⟩
    exact kernel_ok _ q 1 hq hM (Or.inl rfl)

theorem sol : ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k := by
  intro k
  obtain ⟨x, hx⟩ := nonempty (terms k)
  have hmem := Nat.sInf_mem (s := {k' : ℕ | 0 < k' ∧ k' ∉ terms k ∧
    (omega ((terms k).getD 1 0) = omega ((terms k).getD 0 0) →
      omega k' ≠ omega ((terms k).getD 0 0)) ∧
    PrimorialKernel ((terms k).getD 1 0 * (terms k).getD 0 0 * k')}) ⟨x, hx⟩
  exact ⟨hmem.1, hmem.2.1⟩

end A8A373323

theorem OMA.solution : OMA.R_oeis_a373323_R1.H2 := A8A373323.sol
