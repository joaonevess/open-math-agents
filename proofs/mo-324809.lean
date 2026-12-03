import OMAStatements.S_mo_324809

namespace ZetaAux
open OMA.S_mo_324809

theorem sol :
    ∀ (m : ℤ) (n : ℕ), ∃ S : Sublattice (ℤ × (Fin n → ℤ)),
      (S : Set (ℤ × (Fin n → ℤ))) =
        {x | -m ≤ x.1 ∧ x.1 ≤ -1 ∧ ∀ i, 1 + x.1 ≤ x.2 i ∧ x.2 i ≤ m + x.1} ∧
      ∃ e : box m n ≃ S,
        (∀ x, (e x : ℤ × (Fin n → ℤ)) = centers x) ∧
        (∀ x y, e x ≤ e y ↔ y.1.1 ≤ x.1.1 ∧
          ∀ i, x.1.2 i - x.1.1 ≤ y.1.2 i - y.1.1) ∧
        ∀ x y,
          (e.symm (e x ⊓ e y) : ℤ × (Fin n → ℤ)) =
            (max x.1.1 y.1.1, fun i =>
              min (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) + max x.1.1 y.1.1) ∧
          (e.symm (e x ⊔ e y) : ℤ × (Fin n → ℤ)) =
            (min x.1.1 y.1.1, fun i =>
              max (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) + min x.1.1 y.1.1) := by
  intro m n
  let T : Set (ℤ × (Fin n → ℤ)) :=
    {x | -m ≤ x.1 ∧ x.1 ≤ -1 ∧ ∀ i, 1 + x.1 ≤ x.2 i ∧ x.2 i ≤ m + x.1}
  have hsup : SupClosed T := by
    intro x hx y hy
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · show -m ≤ max x.1 y.1
      exact le_max_of_le_left hx1
    · show max x.1 y.1 ≤ -1
      exact max_le hx2 hy2
    · intro i
      show 1 + max x.1 y.1 ≤ max (x.2 i) (y.2 i) ∧ max (x.2 i) (y.2 i) ≤ m + max x.1 y.1
      constructor
      · rcases le_total x.1 y.1 with h | h
        · rw [max_eq_right h]; exact le_max_of_le_right (hy3 i).1
        · rw [max_eq_left h]; exact le_max_of_le_left (hx3 i).1
      · refine max_le ?_ ?_
        · exact (hx3 i).2.trans (by have := le_max_left x.1 y.1; linarith)
        · exact (hy3 i).2.trans (by have := le_max_right x.1 y.1; linarith)
  have hinf : InfClosed T := by
    intro x hx y hy
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · show -m ≤ min x.1 y.1
      exact le_min hx1 hy1
    · show min x.1 y.1 ≤ -1
      exact min_le_of_left_le hx2
    · intro i
      show 1 + min x.1 y.1 ≤ min (x.2 i) (y.2 i) ∧ min (x.2 i) (y.2 i) ≤ m + min x.1 y.1
      constructor
      · refine le_min ?_ ?_
        · exact (by have := min_le_left x.1 y.1; linarith : 1 + min x.1 y.1 ≤ 1 + x.1).trans (hx3 i).1
        · exact (by have := min_le_right x.1 y.1; linarith : 1 + min x.1 y.1 ≤ 1 + y.1).trans (hy3 i).1
      · rcases le_total x.1 y.1 with h | h
        · rw [min_eq_left h]; exact min_le_of_left_le (hx3 i).2
        · rw [min_eq_right h]; exact min_le_of_right_le (hy3 i).2
  let S : Sublattice (ℤ × (Fin n → ℤ)) := ⟨T, hsup, hinf⟩
  refine ⟨S, rfl, ?_⟩
  let e : box m n ≃ S :=
    { toFun := fun x => ⟨centers x.1, by
        have hx : x.1 ∈ box m n := x.2
        obtain ⟨h1, h2, h3⟩ := hx
        refine ⟨?_, ?_, ?_⟩
        · show -m ≤ -x.1.1
          linarith
        · show -x.1.1 ≤ -1
          linarith
        · intro i
          show 1 + -x.1.1 ≤ x.1.2 i - x.1.1 ∧ x.1.2 i - x.1.1 ≤ m + -x.1.1
          have := h3 i
          constructor <;> linarith⟩
      invFun := fun y => ⟨(-y.1.1, fun i => y.1.2 i - y.1.1), by
        have hy : y.1 ∈ T := y.2
        obtain ⟨h1, h2, h3⟩ := hy
        refine ⟨?_, ?_, ?_⟩
        · show 1 ≤ -y.1.1
          linarith
        · show -y.1.1 ≤ m
          linarith
        · intro i
          show 1 ≤ y.1.2 i - y.1.1 ∧ y.1.2 i - y.1.1 ≤ m
          have := h3 i
          constructor <;> linarith⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp [centers]
      right_inv := by
        intro y
        apply Subtype.ext
        simp [centers] }
  refine ⟨e, fun x => rfl, ?_, ?_⟩
  · intro x y
    show centers x.1 ≤ centers y.1 ↔ _
    rw [Prod.le_def]
    simp only [centers, Pi.le_def, neg_le_neg_iff]
  · intro x y
    constructor
    · apply Prod.ext
      · simp [e, centers, Sublattice.coe_inf, max_neg_neg, min_neg_neg]
      · funext i
        simp [e, centers, Sublattice.coe_inf, max_neg_neg, min_neg_neg]
    · apply Prod.ext
      · simp [e, centers, Sublattice.coe_sup, max_neg_neg, min_neg_neg]
      · funext i
        simp [e, centers, Sublattice.coe_sup, max_neg_neg, min_neg_neg]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_324809.main := ZetaAux.sol
