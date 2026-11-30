import OMAReductions.R_oeis_a257314_R1

namespace A8A257314

open OMA.S_oeis_a257314

lemma exists_prime_mod {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (N : ℕ) :
    ∃ p, N < p ∧ p.Prime ∧ q ∣ p + 16 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have hu : IsUnit (-16 : ZMod q) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have h16 : ((16 : ℕ) : ZMod q) = 0 := by
      have := neg_eq_zero.mp h
      exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h16
    have h2 : q ∣ 2 ^ 4 := by norm_num; exact h16
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
  obtain ⟨p, hpN, hp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu N
  refine ⟨p, hpN, hp, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hpq]
  ring

lemma f_succ (k : ℕ) : ∃ x, f (k + 1) = x :: f k := ⟨_, rfl⟩

lemma inv (k : ℕ) : Odd ((f k).headD 0) ∧ Nat.Prime ((f k).headD 0 - 16) ∧ 18 ∈ f k ∧
    (f k).Nodup := by
  induction k with
  | zero => simp [f]; decide
  | succ k ih =>
    obtain ⟨hodd, hpr, h18, hnd⟩ := ih
    have hS : (f (k + 1)) = sInf {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧
        1 < Nat.gcd m ((f k).headD 0)} :: f k := rfl
    have hne : {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧
        1 < Nat.gcd m ((f k).headD 0)}.Nonempty := by
      have h18' : 18 ≤ (f k).headD 0 := by have := hpr.two_le; omega
      have h1 : (f k).headD 0 ≠ 1 := by omega
      have hq : ((f k).headD 0).minFac.Prime := Nat.minFac_prime h1
      have hq2 : ((f k).headD 0).minFac ≠ 2 := by
        intro e
        have hd := Nat.minFac_dvd ((f k).headD 0)
        rw [e] at hd
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
      obtain ⟨p, hpN, hp, hdvd⟩ := exists_prime_mod hq hq2 ((f k).sum)
      refine ⟨p + 16, by simpa using hp, ?_, ?_⟩
      · intro hm
        have := List.le_sum_of_mem hm
        omega
      · have hd : ((f k).headD 0).minFac ∣ Nat.gcd (p + 16) ((f k).headD 0) :=
          Nat.dvd_gcd hdvd (Nat.minFac_dvd _)
        exact lt_of_lt_of_le hq.one_lt
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd)
    obtain ⟨hm1, hm2, _⟩ := Nat.sInf_mem hne
    rw [hS]
    simp only [List.headD_cons]
    refine ⟨?_, hm1, List.mem_cons_of_mem _ h18, List.nodup_cons.mpr ⟨hm2, hnd⟩⟩
    rcases hm1.eq_two_or_odd' with h2 | hodd'
    · exfalso
      have e : sInf {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧
          1 < Nat.gcd m ((f k).headD 0)} = 18 := by omega
      rw [e] at hm2
      exact hm2 h18
    · have hge := hm1.two_le
      obtain ⟨r, hr⟩ := hodd'
      exact ⟨r + 8, by omega⟩

lemma a_eq (k : ℕ) : a (k + 2) = (f k).headD 0 := by
  simp [a]

lemma mem (k n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ k + 2) : a n ∈ f k := by
  induction k generalizing n with
  | zero =>
    interval_cases n <;> simp [a, f]
  | succ k ih =>
    obtain ⟨x, hx⟩ := f_succ k
    rcases Nat.lt_or_ge n (k + 3) with h | h
    · rw [hx]
      exact List.mem_cons_of_mem _ (ih n h1 (by omega))
    · have e : n = (k + 1) + 2 := by omega
      rw [e, a_eq, hx]
      simp

lemma not_mem (k : ℕ) : a (k + 3) ∉ f k := by
  obtain ⟨x, hx⟩ := f_succ k
  have hnd := (inv (k + 1)).2.2.2
  rw [hx] at hnd
  rw [show k + 3 = (k + 1) + 2 by omega, a_eq, hx]
  simp only [List.headD_cons]
  exact (List.nodup_cons.mp hnd).1

lemma prime_a (n : ℕ) (hn : 1 ≤ n) : Nat.Prime (a n - 16) := by
  rcases Nat.eq_or_lt_of_le hn with e | h
  · subst e
    simp [a]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [a_eq]
    exact (inv k).2.1

lemma ne_of_lt' (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 3 with hj | hj
  · have ei : i = 1 := by omega
    have ej : j = 2 := by omega
    subst ei ej
    simp [a, f]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    intro e
    exact not_mem k (e ▸ mem k i hi (by omega))

theorem h1 : (∀ n ≥ 1, Nat.Prime (a n - 16)) ∧ Set.InjOn (fun n => a n - 16) (Set.Ici 1) := by
  refine ⟨fun n hn ↦ prime_a n hn, ?_⟩
  intro i hi j hj hij
  simp only [Set.mem_Ici] at hi hj
  simp only at hij
  have pi := (prime_a i hi).two_le
  have pj := (prime_a j hj).two_le
  have e : a i = a j := by omega
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (ne_of_lt' i j hi h)
  · exact h
  · exact absurd e.symm (ne_of_lt' j i hj h)

end A8A257314

theorem OMA.solution : OMA.R_oeis_a257314_R1.H1 := A8A257314.h1
