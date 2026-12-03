import OMAStatements.S_mo_218623

open OMA.S_mo_218623

namespace ZetaAux

lemma sumNeg {α : Type*} (l : List α) (f : α → ℚ) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; ring

lemma key (xs : List ℕ) (g : ℕ → ℚ) :
    (lcmTable xs).sum (fun d c => (c : ℚ) * g d) =
      (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * g (ys.foldr Nat.lcm 1)).sum := by
  induction xs generalizing g with
  | nil => simp [lcmTable]
  | cons a xs ih =>
    have h : lcmTable (a :: xs) = lcmTable xs - (lcmTable xs).mapDomain (Nat.lcm a) := by
      simp [lcmTable]
    rw [h, Finsupp.sum_sub_index, Finsupp.sum_mapDomain_index, ih, ih (fun d => g (Nat.lcm a d))]
    · rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map]
      have : ((xs.sublists'.map ((fun ys : List ℕ => (-1 : ℚ) ^ ys.length * g (ys.foldr Nat.lcm 1)) ∘
          List.cons a)).sum) =
          -((xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * g (Nat.lcm a (ys.foldr Nat.lcm 1))).sum) := by
        rw [← sumNeg]
        congr 1
        apply List.map_congr_left
        intro ys _
        simp [pow_succ]
      rw [this]
      ring
    all_goals (intros; push_cast; simp [add_mul, sub_mul])

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro xs
  have := ZetaAux.key xs (fun d => ((d : ℕ) : ℚ)⁻¹)
  unfold density
  simp only [div_eq_mul_inv] at this ⊢
  rw [this]
