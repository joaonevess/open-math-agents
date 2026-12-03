import OMAStatements.S_mo_474898
import Mathlib


open OMA.S_mo_474898

namespace ZetaAux474898

universe u
variable {M : Type u} (A : PRAModel M)

theorem lemA (a : M) : a = A.zero ∨ a = A.succ (A.pred a) := by
  have h := A.induction_qf
    (Formula.disj (Formula.equal (Term.var none) Term.zero)
      (Formula.equal (Term.var none) (Term.succ (Term.pred (Term.var none)))))
    (by simp [Formula.holds, Term.eval])
    (by intro b _; simp [Formula.holds, Term.eval, A.pred_succ]) a
  simpa [Formula.holds, Term.eval] using h

theorem lemAddZ (a : M) : A.add A.zero a = a := by
  have h := A.induction_qf
    (Formula.equal (Term.add Term.zero (Term.var none)) (Term.var none))
    (by simp [Formula.holds, Term.eval, A.add_zero])
    (by intro b hb; simp [Formula.holds, Term.eval, A.add_succ] at hb ⊢; rw [hb]) a
  simpa [Formula.holds, Term.eval] using h

theorem lemAddS (y b : M) : A.add (A.succ y) b = A.succ (A.add y b) := by
  have h := A.induction_qf
    (Formula.equal (Term.add (Term.succ (Term.var (some y))) (Term.var none))
      (Term.succ (Term.add (Term.var (some y)) (Term.var none))))
    (by simp [Formula.holds, Term.eval, A.add_zero])
    (by intro c hc; simp [Formula.holds, Term.eval, A.add_succ] at hc ⊢; rw [hc]) b
  simpa [Formula.holds, Term.eval] using h

theorem lemT (x y : M) :
    A.sub (A.succ x) y = A.succ (A.sub x y) ∨ A.sub (A.succ x) y = A.zero := by
  have h := A.induction_qf
    (Formula.disj
      (Formula.equal (Term.sub (Term.succ (Term.var (some x))) (Term.var none))
        (Term.succ (Term.sub (Term.var (some x)) (Term.var none))))
      (Formula.equal (Term.sub (Term.succ (Term.var (some x))) (Term.var none)) Term.zero))
    (by simp [Formula.holds, Term.eval, A.sub_zero])
    (by
      intro b hb
      simp only [Formula.holds, Term.eval, Option.getD_some, Option.getD_none, A.sub_succ] at hb ⊢
      rcases hb with hb | hb
      · rw [hb, A.pred_succ]
        rcases lemA A (A.sub x b) with h1 | h1
        · right; exact h1
        · left; exact h1
      · right; rw [hb, A.pred_zero]) y
  simpa [Formula.holds, Term.eval] using h

theorem lemZ (x y : M) :
    A.sub (A.succ x) y = A.zero ∨ x = A.add y (A.sub x y) := by
  have h := A.induction_qf
    (Formula.disj
      (Formula.equal (Term.sub (Term.succ (Term.var (some x))) (Term.var none)) Term.zero)
      (Formula.equal (Term.var (some x))
        (Term.add (Term.var none) (Term.sub (Term.var (some x)) (Term.var none)))))
    (by simp [Formula.holds, Term.eval, A.sub_zero, lemAddZ])
    (by
      intro b hb
      simp only [Formula.holds, Term.eval, Option.getD_some, Option.getD_none, A.sub_succ] at hb ⊢
      rcases hb with hb | hb
      · left; rw [hb, A.pred_zero]
      · rcases lemT A x b with hT | hT
        · rcases lemA A (A.sub x b) with hd | hd
          · left; rw [hT, A.pred_succ]; exact hd
          · right
            rw [lemAddS, ← A.add_succ, ← hd]
            exact hb
        · left; rw [hT, A.pred_zero]) y
  simpa [Formula.holds, Term.eval] using h

theorem lemSign (a : M) (h : A.sign a = A.zero) : a = A.zero := by
  rcases lemA A a with h1 | h1
  · exact h1
  · rw [h1, A.sign_succ] at h
    exact absurd h (A.succ_ne_zero _)

theorem part2 (x y : M) (h : A.sub (A.succ x) y = A.succ A.zero) : x = y := by
  have hne : A.sub (A.succ x) y ≠ A.zero := by
    rw [h]; exact A.succ_ne_zero _
  rcases lemZ A x y with hz | hz
  · exact absurd hz hne
  · rcases lemT A x y with hT | hT
    · rw [h] at hT
      have hd : A.sub x y = A.zero := A.succ_inj hT.symm
      rw [hd, A.add_zero] at hz
      exact hz
    · exact absurd hT hne

end ZetaAux474898

theorem OMA.solution : type_of% @OMA.S_mo_474898.main := by
  intro M A
  refine ⟨?_, fun x y h => ZetaAux474898.part2 A x y h, ?_⟩
  · intro x y h
    simp only [PRAModel.lessTerm, A.sub_succ] at h ⊢
    have h1 := ZetaAux474898.lemSign A _ h
    rcases ZetaAux474898.lemA A (A.sub (A.succ x) y) with h2 | h2
    · left; rw [h2, A.sign_zero]
    · right
      apply ZetaAux474898.part2 A x y
      rw [h2, h1]
  · intro a h
    rcases ZetaAux474898.lemA A a with h1 | h1
    · rw [h1, A.pred_zero] at h
      exact absurd h.symm (A.succ_ne_zero _)
    · rw [h1, h]
