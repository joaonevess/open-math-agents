import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1
-- Credit: @joaonevess
-- d=292: 19602880710043505617 | 2^292+1, 17 | p+1 and 17 | 2^292+1 (S4)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  refine lucas_primality 19602880710043505617 (11 : ZMod 19602880710043505617) ?_ (fun q hq hd => ?_)
  · rw [show 19602880710043505617 - 1 = 19602880710043505616 from by norm_num]
    reduce_mod_char
  · have e : 19602880710043505617 - 1 = [2 ^ 4, 3 ^ 3, 7 ^ 1, 73 ^ 1, 2347 ^ 1, 26717 ^ 1, 1416167 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 2 = 9801440355021752808 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 9801440355021752808 = ((19602880710043505616 : ℕ) : ZMod 19602880710043505617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 3 = 6534293570014501872 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 6534293570014501872 = ((4941238039005650678 : ℕ) : ZMod 19602880710043505617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 7 = 2800411530006215088 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 2800411530006215088 = ((18155219356987506185 : ℕ) : ZMod 19602880710043505617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 73 = 268532612466349392 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 268532612466349392 = ((15787037513506703924 : ℕ) : ZMod 19602880710043505617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 2347 = 8352313894351728 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 8352313894351728 = ((11069746094553276543 : ℕ) : ZMod 19602880710043505617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 26717 = 733723124229648 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 733723124229648 = ((15371605479806332038 : ℕ) : ZMod 19602880710043505617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 1416167 = 13842209788848 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 13842209788848 = ((3416496384498556845 : ℕ) : ZMod 19602880710043505617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem k_step {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 292 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, _, S6, _, _⟩ := facts hP hK E
  have hdiv_p : 19602880710043505617 ∣ 2 ^ 292 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have hdiv_17 : 17 ∣ 2 ^ 292 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have gp : 19602880710043505617 ∈ P :=
    S2 19602880710043505617 prime_19602880710043505617 (by norm_num) (hnz (by norm_num)) (hdiv_p.trans hd)
  exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (hdiv_17.trans hd) 19602880710043505617 gp (by norm_num)

private theorem absurd_step {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hcls : padicValNat 2 n % 584 = 292) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 292) = 292 := by
    rw [ha]
    exact hcls
  exact k_step hP E (two_pow_add_one_dvd_of_odd_mul (d := 292) hD)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro _ _ _ _ hcls
  intros
  exact (OMA.Helpers.absurd_step h hiff hcls).elim
