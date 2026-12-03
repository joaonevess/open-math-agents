import OMAStatements.S_mo_38044

namespace ZetaAux
open OMA.S_mo_38044

lemma surj_of {k n r : ℕ} (hr : 0 < r) (f : Fin k → Fin n)
    (hf : ∀ b, r ≤ Nat.card {x : Fin k // f x = b}) : Function.Surjective f := by
  intro b
  have h := lt_of_lt_of_le hr (hf b)
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.1 h).1
  exact ⟨x, hx⟩

def toPart {k n r : ℕ} (hr : 0 < r) (f : Assignments k n r) : Partition k n r :=
  ⟨Setoid.ker f.1, by
    rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective f.1 (surj_of hr f.1 f.2))]
    simp, fun x => f.2 (f.1 x)⟩

lemma hrel_of {k n r : ℕ} (hr : 0 < r) (s : Partition k n r)
    (f : {f : Assignments k n r // toPart hr f = s}) (x y : Fin k) :
    s.1.r x y ↔ f.1.1 x = f.1.1 y := by
  obtain ⟨f, rfl⟩ := f
  exact Iff.rfl

lemma cond_of {k n r : ℕ} (s : Partition k n r) (e : Quotient s.1 ≃ Fin n) :
    ∀ b, r ≤ Nat.card {x : Fin k // e (Quotient.mk s.1 x) = b} := by
  intro b
  obtain ⟨x0, hx0⟩ := Quotient.exists_rep (e.symm b)
  have h := s.2.2 x0
  refine h.trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)))
  rw [← Equiv.eq_symm_apply, ← hx0]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

lemma eq_of {k n r : ℕ} (hr : 0 < r) (s : Partition k n r) (e : Quotient s.1 ≃ Fin n) :
    toPart hr ⟨fun x => e (Quotient.mk s.1 x), cond_of s e⟩ = s := by
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  show e (Quotient.mk s.1 x) = e (Quotient.mk s.1 y) ↔ s.1.r x y
  rw [e.injective.eq_iff]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

noncomputable def fibreEquiv {k n r : ℕ} (hr : 0 < r) (s : Partition k n r) :
    {f : Assignments k n r // toPart hr f = s} ≃ (Quotient s.1 ≃ Fin n) where
  toFun f := Equiv.ofBijective
    (Quotient.lift f.1.1 (fun x y h => (hrel_of hr s f x y).1 h))
    ⟨fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun x y h =>
        Quotient.sound ((hrel_of hr s f x y).2 h),
      fun b => by
        obtain ⟨x, hx⟩ := surj_of hr f.1.1 f.1.2 b
        exact ⟨Quotient.mk s.1 x, hx⟩⟩
  invFun e := ⟨⟨fun x => e (Quotient.mk s.1 x), cond_of s e⟩, eq_of hr s e⟩
  left_inv f := rfl
  right_inv e := by
    ext q
    induction q using Quotient.inductionOn
    rfl

lemma card_fibre {k n r : ℕ} (hr : 0 < r) (s : Partition k n r) :
    Nat.card {f : Assignments k n r // toPart hr f = s} = n.factorial := by
  classical
  rw [Nat.card_congr (fibreEquiv hr s)]
  have : Fintype (Quotient s.1) := Fintype.ofFinite _
  have h : Fintype.card (Quotient s.1) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact s.2.1
  let e0 := Fintype.equivFinOfCardEq h
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv e0, h]

end ZetaAux

open OMA.S_mo_38044 in
theorem OMA.solution : type_of% @OMA.S_mo_38044.main := by
  classical
  refine ⟨fun k n r => Nat.card (Partition k n r), ?_⟩
  intro k n r hr
  refine ⟨rfl, ?_⟩
  have : Finite (Partition k n r) := by
    refine Finite.of_injective (fun s : Partition k n r => fun x y : Fin k => s.1.r x y) ?_
    intro s t h
    apply Subtype.ext
    apply Setoid.ext
    intro x y
    exact (congrFun (congrFun h x) y).to_iff
  have : Fintype (Partition k n r) := Fintype.ofFinite _
  have h1 : Nat.card (Assignments k n r) = Nat.card (Partition k n r) * n.factorial := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (ZetaAux.toPart hr)), Nat.card_sigma]
    simp only [ZetaAux.card_fibre hr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_eq_fintype_card]
  rw [h1, Nat.mul_div_cancel _ (Nat.factorial_pos n)]
