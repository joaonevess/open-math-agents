import OMAReductions.R_oeis_a322605_R1

namespace A7Ulam
open OMA.S_oeis_a322605

theorem next_eq (l : List ℕ) (v : ℕ) (h1 : l.headD 0 < v) (h2 : reps l v = 1)
    (h3 : ∀ p < v, l.headD 0 < p → reps l p ≠ 1) : next l = v := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨h1, h2⟩
  · apply le_csInf (show Set.Nonempty {p : ℕ | l.headD 0 < p ∧ reps l p = 1} from ⟨v, h1, h2⟩)
    rintro p ⟨hp1, hp2⟩
    by_contra hlt
    exact h3 p (by omega) hp1 hp2

theorem u1 : ulamL 1 = [3, 2, 1] := by
  show next (ulamL 0) :: ulamL 0 = _
  rw [show ulamL 0 = [2, 1] from rfl, next_eq _ 3 (by decide) (by decide) (by decide)]

theorem u2 : ulamL 2 = [4, 3, 2, 1] := by
  show next (ulamL 1) :: ulamL 1 = _
  rw [u1, next_eq _ 4 (by decide) (by decide) (by decide)]

theorem u3 : ulamL 3 = [6, 4, 3, 2, 1] := by
  show next (ulamL 2) :: ulamL 2 = _
  rw [u2, next_eq _ 6 (by decide) (by decide) (by decide)]

theorem u4 : ulamL 4 = [8, 6, 4, 3, 2, 1] := by
  show next (ulamL 3) :: ulamL 3 = _
  rw [u3, next_eq _ 8 (by decide) (by decide) (by decide)]

theorem u5 : ulamL 5 = [11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 4) :: ulamL 4 = _
  rw [u4, next_eq _ 11 (by decide) (by decide) (by decide)]

theorem u6 : ulamL 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 5) :: ulamL 5 = _
  rw [u5, next_eq _ 13 (by decide) (by decide) (by decide)]

theorem u7 : ulamL 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 6) :: ulamL 6 = _
  rw [u6, next_eq _ 16 (by decide) (by decide) (by decide)]

theorem u8 : ulamL 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 7) :: ulamL 7 = _
  rw [u7, next_eq _ 18 (by decide) (by decide) (by decide)]

theorem u9 : ulamL 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 8) :: ulamL 8 = _
  rw [u8, next_eq _ 26 (by decide) (by decide) (by decide)]

theorem u10 : ulamL 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 9) :: ulamL 9 = _
  rw [u9, next_eq _ 28 (by decide) (by decide) (by decide)]

theorem u11 : ulamL 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 10) :: ulamL 10 = _
  rw [u10, next_eq _ 36 (by decide) (by decide) (by decide)]

theorem u12 : ulamL 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 11) :: ulamL 11 = _
  rw [u11, next_eq _ 38 (by decide) (by decide) (by decide)]

theorem u13 : ulamL 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 12) :: ulamL 12 = _
  rw [u12, next_eq _ 47 (by decide) (by decide) (by decide)]

/-- The sum of the two largest entries of a strictly decreasing list has one representation. -/
theorem reps_top (a b : ℕ) (t : List ℕ) (h : (a :: b :: t).Pairwise (· > ·)) :
    reps (a :: b :: t) (a + b) = 1 := by
  unfold reps
  rw [Finset.card_eq_one]
  refine ⟨(b, a), ?_⟩
  have hab : b < a := List.rel_of_pairwise_cons h (by simp)
  have hbt : ∀ x ∈ t, x < b := by
    intro x hx
    exact List.rel_of_pairwise_cons (List.Pairwise.of_cons h) hx
  have hat : ∀ x ∈ t, x < a := fun x hx => lt_trans (hbt x hx) hab
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_cons,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy, hs⟩
    rcases hy with rfl | rfl | hy
    · rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := hat x hx; omega
    · rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := hbt x hx; omega
    · have := hbt y hy
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := hbt x hx; omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hab, by omega⟩

theorem inv (k : ℕ) : ∃ a b t, ulamL k = a :: b :: t ∧ 0 < b ∧ (ulamL k).Pairwise (· > ·) := by
  induction k with
  | zero => exact ⟨2, 1, [], rfl, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨a, b, t, hk, hb, hp0⟩ := ih
    have hp : (a :: b :: t).Pairwise (· > ·) := hk ▸ hp0
    have hab : b < a := List.rel_of_pairwise_cons hp (List.mem_cons_self ..)
    have hne : {p : ℕ | (ulamL k).headD 0 < p ∧ reps (ulamL k) p = 1}.Nonempty := by
      refine ⟨a + b, ?_, ?_⟩
      · rw [hk]
        simp only [List.headD_cons]
        omega
      · rw [hk]; exact reps_top a b t hp
    have hmem := Nat.sInf_mem hne
    have hgt : a < next (ulamL k) := by
      have h1 := hmem.1
      rw [hk] at h1
      simpa [next, hk] using h1
    refine ⟨next (ulamL k), a, b :: t, by rw [ulamL, hk], by omega, ?_⟩
    rw [ulamL, List.pairwise_cons]
    refine ⟨?_, hp0⟩
    intro x hx
    rw [hk] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hgt
    · exact lt_trans (List.rel_of_pairwise_cons hp hx) hgt

theorem suffix_le (m k : ℕ) (h : m ≤ k) : ulamL m <:+ ulamL k := by
  induction k, h using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ k _ ih =>
    exact ih.trans (List.suffix_cons _ _)

theorem isUlam_small (y : ℕ) (hy : y < 47) :
    IsUlam y ↔ y ∈ [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  constructor
  · rintro ⟨k, hk⟩
    have h13 : y ∈ ulamL 13 := by
      rcases le_total k 13 with h | h
      · exact (suffix_le k 13 h).subset hk
      · obtain ⟨p, hp⟩ := suffix_le 13 k h
        obtain ⟨_, _, _, _, _, hpw⟩ := inv k
        rw [← hp] at hk hpw
        rcases List.mem_append.mp hk with hk | hk
        · rw [List.pairwise_append] at hpw
          have := hpw.2.2 y hk 47 (by rw [u13]; simp)
          omega
        · exact hk
    rw [u13] at h13
    rcases List.mem_cons.mp h13 with rfl | h
    · omega
    · exact h
  · intro h
    exact ⟨13, by rw [u13]; exact List.mem_cons_of_mem _ h⟩

def Q (k : ℕ) : Prop :=
  (∃ u < k, u ∈ [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] ∧ k ≤ 2 * u) ∧
    ∀ u < k, u ∈ [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] → k ≤ 2 * u →
      k - u ∈ [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]

instance (k : ℕ) : Decidable (Q k) := by unfold Q; infer_instance

theorem P_iff (k : ℕ) (hk : k ≤ 44) : P k ↔ Q k := by
  unfold P Q
  constructor
  · rintro ⟨⟨u, hu, h1, h2⟩, h⟩
    refine ⟨⟨u, h2, (isUlam_small u (by omega)).1 hu, h1⟩, ?_⟩
    intro v hv hvU hkv
    exact (isUlam_small (k - v) (by omega)).1 (h v ((isUlam_small v (by omega)).2 hvU) hkv hv)
  · rintro ⟨⟨u, hu, h1, h2⟩, h⟩
    refine ⟨⟨u, (isUlam_small u (by omega)).2 h1, h2, hu⟩, ?_⟩
    intro v hv hkv hvk
    exact (isUlam_small (k - v) (by omega)).2 (h v hvk ((isUlam_small v (by omega)).1 hv) hkv)

theorem tab : ∀ k : ℕ, k ≤ 44 →
    (Q k ↔ k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ)) := by
  decide

end A7Ulam

theorem OMA.solution : OMA.R_oeis_a322605_R1.H1 := by
  intro k hk
  rw [A7Ulam.P_iff k hk]
  exact A7Ulam.tab k hk
