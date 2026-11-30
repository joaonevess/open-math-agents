import OMAReductions.R_oeis_a252984_R1

open OMA.S_oeis_a252984

namespace A7A252984

theorem next_eq (L : List ℕ) (v : ℕ)
    (hv : (1 ≤ v ∧ v ∉ L ∧ (L.sum + v) ∣ L.prod * v) ∧
      ∀ m < v, ¬ (1 ≤ m ∧ m ∉ L ∧ (L.sum + m) ∣ L.prod * m)) :
    next L = v := by
  unfold next
  apply le_antisymm (Nat.sInf_le hv.1)
  have hne : {m : ℕ | 1 ≤ m ∧ m ∉ L ∧ (L.sum + m) ∣ L.prod * m}.Nonempty := ⟨v, hv.1⟩
  by_contra hlt
  push_neg at hlt
  exact hv.2 _ hlt (Nat.sInf_mem hne)

theorem step (k : ℕ) (L : List ℕ) (v : ℕ) (h : tab k = L)
    (hv : (1 ≤ v ∧ v ∉ L ∧ (L.sum + v) ∣ L.prod * v) ∧
      ∀ m < v, ¬ (1 ≤ m ∧ m ∉ L ∧ (L.sum + m) ∣ L.prod * m)) :
    tab (k + 1) = L ++ [v] := by
  show tab k ++ [next (tab k)] = L ++ [v]
  rw [h, next_eq L v hv]

end A7A252984

theorem OMA.solution : OMA.R_oeis_a252984_R1.H1 := by
  have h0 : tab 0 = [4] := rfl
  have h1 := A7A252984.step 0 _ 12 h0 (by decide)
  have h2 := A7A252984.step 1 _ 8 h1 (by decide)
  have h3 := A7A252984.step 2 _ 24 h2 (by decide)
  have h4 := A7A252984.step 3 _ 6 h3 (by decide)
  have h5 := A7A252984.step 4 _ 10 h4 (by decide)
  have h6 := A7A252984.step 5 _ 16 h5 (by decide)
  have h7 := A7A252984.step 6 _ 20 h6 (by decide)
  have h8 := A7A252984.step 7 _ 25 h7 (by decide)
  have h9 := A7A252984.step 8 _ 3 h8 (by decide)
  have h10 := A7A252984.step 9 _ 7 h9 (by decide)
  have h11 := A7A252984.step 10 _ 5 h10 (by decide)
  have h12 := A7A252984.step 11 _ 22 h11 (by decide)
  have h13 := A7A252984.step 12 _ 13 h12 (by decide)
  have h14 := A7A252984.step 13 _ 1 h13 (by decide)
  have h15 := A7A252984.step 14 _ 19 h14 (by decide)
  have h16 := A7A252984.step 15 _ 14 h15 (by decide)
  have h17 := A7A252984.step 16 _ 11 h16 (by decide)
  have h18 := A7A252984.step 17 _ 27 h17 (by decide)
  have h19 := A7A252984.step 18 _ 9 h18 (by decide)
  have h20 := A7A252984.step 19 _ 17 h19 (by decide)
  have h21 := A7A252984.step 20 _ 2 h20 (by decide)
  intro m hm1 hm3
  interval_cases m
  · exact ⟨14, by norm_num, show (tab 14).getD 14 0 = 1 by rw [h14]; rfl⟩
  · exact ⟨21, by norm_num, show (tab 21).getD 21 0 = 2 by rw [h21]; rfl⟩
  · exact ⟨9, by norm_num, show (tab 9).getD 9 0 = 3 by rw [h9]; rfl⟩
