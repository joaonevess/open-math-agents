import OMAReductions.R_oeis_a358209_R1

namespace A7A358209

open OMA.S_oeis_a358209

noncomputable def S (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k

lemma len (m : ℕ) : (L m).length = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [L, ih]

lemma S_ge (n : ℕ) (hn : 2 ≤ n) : 2 ≤ S n := by
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors Nat.prime_two]
  calc 2 ≤ ArithmeticFunction.sigma 1 2 := by omega
    _ ≤ S n := Finset.single_le_sum (f := fun k => ArithmeticFunction.sigma 1 k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by norm_num, hn⟩)

lemma next_mem (l : List ℕ) (hl : 2 ≤ l.length) :
    0 < nextTerm l ∧ nextTerm l ∉ l ∧
      1 < Nat.gcd (nextTerm l) (S l.length) := by
  have hS := S_ge l.length hl
  have h : sInf {x : ℕ | 0 < x ∧ x ∉ l ∧ 1 < Nat.gcd x (S l.length)} ∈
      {x : ℕ | 0 < x ∧ x ∉ l ∧ 1 < Nat.gcd x (S l.length)} := by
    apply Nat.sInf_mem
    refine ⟨S l.length * (l.sum + 1), Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
    · intro hmem
      have h1 := List.le_sum_of_mem hmem
      have h2 := Nat.mul_le_mul_right (l.sum + 1) hS
      omega
    · rw [Nat.gcd_eq_right (dvd_mul_right (S l.length) _)]
      omega
  exact h

lemma props (m : ℕ) : (∀ x ∈ L m, 0 < x) ∧ (L m).Nodup := by
  induction m with
  | zero => simp only [L]; decide
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have hn := next_mem (L m) (by rw [len]; omega)
    rw [L]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h1 x hx
      · exact hn.1
    · rw [← List.concat_eq_append]
      exact List.Nodup.concat hn.2.1 h2

lemma getD_stable (m j i : ℕ) (h : m ≤ j) (hi : i < m + 2) :
    (L j).getD i 0 = (L m).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [L, List.getD_append _ _ _ _ (by rw [len]; omega), ih]

lemma mem_mono {x j k : ℕ} (h : j ≤ k) (hx : x ∈ L j) : x ∈ L k := by
  induction k, h using Nat.le_induction with
  | base => exact hx
  | succ k hk ih => rw [L]; exact List.mem_append_left _ ih

lemma a_eq (i j : ℕ) (h : i ≤ j) : a (i + 1) = (L j).getD i 0 := by
  unfold a
  simp only [Nat.add_sub_cancel]
  rw [getD_stable i (i + 1) i (by omega) (by omega), getD_stable i j i h (by omega)]

lemma mem_a {x j : ℕ} (hx : x ∈ L j) : ∃ n, 1 ≤ n ∧ a n = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < j + 2 := len j ▸ hi
  refine ⟨i + 1, by omega, ?_⟩
  rw [a_eq i (j + 2) (by omega), getD_stable j (j + 2) i (by omega) hi',
    List.getD_eq_getElem _ _ hi]

lemma odd_geom (i : ℕ) : Odd (∑ k ∈ Finset.range (i + 1), 2 ^ k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    exact ih.add_even (Nat.even_pow.mpr ⟨even_two, by omega⟩)

lemma S_succ (n : ℕ) : S (n + 1) = S n + ArithmeticFunction.sigma 1 (n + 1) :=
  Finset.sum_Icc_succ_top (by omega) _

lemma evens_infinite : {j : ℕ | Even (S (j + 2))}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hlt : N + 3 < 2 ^ (N + 3) := Nat.lt_two_pow_self
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ (N + 3) = c + 1 := ⟨2 ^ (N + 3) - 1, by omega⟩
  have hodd : Odd (ArithmeticFunction.sigma 1 (c + 1)) := by
    rw [← hc, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    exact odd_geom _
  rcases Nat.even_or_odd (S c) with h | h
  · refine ⟨c - 2, ?_, by omega⟩
    show Even (S (c - 2 + 2))
    rwa [show c - 2 + 2 = c by omega]
  · refine ⟨c - 1, ?_, by omega⟩
    show Even (S (c - 1 + 2))
    rw [show c - 1 + 2 = c + 1 by omega, S_succ]
    exact h.add_odd hodd

end A7A358209

open OMA.S_oeis_a358209 in
theorem OMA.solution : OMA.R_oeis_a358209_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    rw [A7A358209.a_eq i i le_rfl]
    have hi : i < (L i).length := by rw [A7A358209.len]; omega
    rw [List.getD_eq_getElem _ _ hi]
    exact (A7A358209.props i).1 _ (List.getElem_mem hi)
  · intro x hx y hy hxy
    simp only [Set.mem_setOf_eq] at hx hy
    obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = j + 1 := ⟨y - 1, by omega⟩
    rw [A7A358209.a_eq i (i + j) (by omega), A7A358209.a_eq j (i + j) (by omega)] at hxy
    have hi : i < (L (i + j)).length := by rw [A7A358209.len]; omega
    have hj : j < (L (i + j)).length := by rw [A7A358209.len]; omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hxy
    have := ((A7A358209.props (i + j)).2.getElem_inj_iff).mp hxy
    omega
  · intro m hm hev
    by_contra hno
    push_neg at hno
    have hnot : ∀ j, m ∉ L j := fun j hj => by
      obtain ⟨n, hn, h⟩ := A7A358209.mem_a hj
      exact hno n hn h
    have hle : ∀ j ∈ {j : ℕ | Even (A7A358209.S (j + 2))}, nextTerm (L j) ≤ m := by
      intro j hj
      have hj' : Even (A7A358209.S (j + 2)) := hj
      have h2 : 2 ∣ Nat.gcd m (A7A358209.S (j + 2)) :=
        Nat.dvd_gcd (even_iff_two_dvd.mp hev) (even_iff_two_dvd.mp hj')
      have hpos : 0 < Nat.gcd m (A7A358209.S (j + 2)) := Nat.gcd_pos_of_pos_left _ (by omega)
      have h3 := Nat.le_of_dvd hpos h2
      have hmem : m ∈ {x : ℕ | 0 < x ∧ x ∉ L j ∧
          1 < Nat.gcd x (∑ k ∈ Finset.Icc 1 (L j).length, ArithmeticFunction.sigma 1 k)} := by
        refine ⟨by omega, hnot j, ?_⟩
        rw [A7A358209.len]
        exact h3
      exact Nat.sInf_le hmem
    have hinj : Set.InjOn (fun j => nextTerm (L j)) {j : ℕ | Even (A7A358209.S (j + 2))} := by
      have key : ∀ j k : ℕ, j < k → nextTerm (L j) ≠ nextTerm (L k) := by
        intro j k h hjk
        have hm : nextTerm (L j) ∈ L k :=
          A7A358209.mem_mono (j := j + 1) (by omega) (by rw [L]; simp)
        exact (A7A358209.next_mem (L k) (by rw [A7A358209.len]; omega)).2.1 (hjk ▸ hm)
      intro j _ k _ hjk
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact key j k h hjk
      · exact key k j h hjk.symm
    apply A7A358209.evens_infinite
    apply Set.Finite.of_finite_image _ hinj
    exact (Set.finite_Iic m).subset (by rintro _ ⟨j, hj, rfl⟩; exact hle j hj)
