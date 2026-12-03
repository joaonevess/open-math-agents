import OMAStatements.S_mo_436232
import Mathlib

namespace ZetaAux436232
open OMA.S_mo_436232

lemma search_iff : ∀ (k : ℕ) (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
    (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v) := by
  intro k rows
  induction rows with
  | nil => intro b v _; simp [search, feasible]
  | cons r rs ih =>
    intro b v hpos
    obtain ⟨d, w⟩ := r
    have hd : 0 < d := hpos _ (List.mem_cons_self ..)
    have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => hpos r (List.mem_cons_of_mem _ hr)
    simp only [search, feasible, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨m, hm, h⟩
      exact ⟨m, (Nat.le_div_iff_mul_le hd).mp (Nat.lt_succ_iff.mp hm), (ih _ _ hrs).mp h⟩
    · rintro ⟨m, hm, h⟩
      exact ⟨m, Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hd).mpr hm), (ih _ _ hrs).mpr h⟩

lemma seven_pos : ∀ r ∈ seven, 0 < r.1 := by
  intro r hr
  simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma s15 : search seven 15 0 = false := by decide

lemma s16 : search seven 16 0 = true := by decide

theorem sol :
    (∀ (k : ℕ) (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
      (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v)) ∧
    (¬ feasible seven 15 0 ∧ feasible seven 16 0) := by
  refine ⟨search_iff, ?_, ?_⟩
  · intro h
    have := (search_iff 14 seven 15 0 seven_pos).mpr h
    rw [s15] at this
    exact Bool.false_ne_true this
  · exact (search_iff 14 seven 16 0 seven_pos).mp s16

end ZetaAux436232

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := ZetaAux436232.sol
