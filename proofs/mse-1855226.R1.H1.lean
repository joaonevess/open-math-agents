import OMAReductions.R_mse_1855226_R1
import Mathlib

open OMA.S_mse_1855226

namespace A9MSE

noncomputable def toPoly : Term → MvPolynomial ℕ ℕ
  | .var n => MvPolynomial.X n
  | .zero => 0
  | .one => 1
  | .add s t => toPoly s + toPoly t
  | .mul s t => toPoly s * toPoly t
  | .gcd _ _ => 0
  | .lcm _ _ => 0

lemma poly_eq {P Q : MvPolynomial ℕ ℕ}
    (h : ∀ env : ℕ → ℕ, MvPolynomial.eval env P = MvPolynomial.eval env Q) : P = Q := by
  apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℤ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  choose y hy using fun i => hx i (Set.mem_univ i)
  have hxy : x = (Nat.castRingHom ℤ) ∘ y := by
    funext i; simp [hy i]
  have key : ∀ R : MvPolynomial ℕ ℕ, MvPolynomial.eval x (MvPolynomial.map (Nat.castRingHom ℤ) R) =
      (Nat.castRingHom ℤ) (MvPolynomial.eval y R) := by
    intro R
    rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.hom_eval₂, hxy]
    rfl
  rw [key, key, h y]

def ax : List (Term × Term) :=
  [(.add (.add (.var 0) (.var 1)) (.var 2), .add (.var 0) (.add (.var 1) (.var 2))),
   (.add (.var 0) (.var 1), .add (.var 1) (.var 0)),
   (.add .zero (.var 0), .var 0),
   (.mul (.mul (.var 0) (.var 1)) (.var 2), .mul (.var 0) (.mul (.var 1) (.var 2))),
   (.mul (.var 0) (.var 1), .mul (.var 1) (.var 0)),
   (.mul .one (.var 0), .var 0),
   (.mul .zero (.var 0), .zero),
   (.mul (.var 0) (.add (.var 1) (.var 2)), .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))]

lemma ax_nat : ∀ e ∈ ax, Satisfies natAlg e := by
  intro e he
  simp only [ax, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro env <;>
    simp only [eval, natAlg] <;> ring

theorem h1 : ∃ E : Finset (Term × Term),
    (∀ e ∈ E, Satisfies natAlg e) ∧
    ∀ (α : Type) (A : Alg α),
      (∀ e ∈ E, Satisfies A e) →
      ∀ e : Term × Term,
        (∀ p : Term → Prop,
          (∀ x, p (Term.var x)) → p Term.zero → p Term.one →
            (∀ s t, p s → p t → p (Term.add s t)) →
            (∀ s t, p s → p t → p (Term.mul s t)) →
            p e.1 ∧ p e.2) →
        Satisfies natAlg e → Satisfies A e := by
  classical
  refine ⟨ax.toFinset, fun e he => ax_nat e (List.mem_toFinset.mp he), ?_⟩
  intro α A hA e hred hnat
  have hA' : ∀ e ∈ ax, Satisfies A e := fun e he => hA e (List.mem_toFinset.mpr he)
  let ev3 : α → α → α → ℕ → α := fun a b c i => if i = 0 then a else if i = 1 then b else c
  have g : ∀ k : Fin 8, ∀ a b c : α, eval A (ev3 a b c) (ax.get ⟨k.1, by simp [ax]⟩).1 =
      eval A (ev3 a b c) (ax.get ⟨k.1, by simp [ax]⟩).2 :=
    fun k a b c => hA' _ (List.get_mem _ _) _
  have a1 : ∀ a b c, A.add (A.add a b) c = A.add a (A.add b c) := by
    intro a b c; simpa [ax, eval, ev3] using g 0 a b c
  have a2 : ∀ a b, A.add a b = A.add b a := by
    intro a b; simpa [ax, eval, ev3] using g 1 a b a
  have a3 : ∀ a, A.add A.zero a = a := by
    intro a; simpa [ax, eval, ev3] using g 2 a a a
  have a4 : ∀ a b c, A.mul (A.mul a b) c = A.mul a (A.mul b c) := by
    intro a b c; simpa [ax, eval, ev3] using g 3 a b c
  have a5 : ∀ a b, A.mul a b = A.mul b a := by
    intro a b; simpa [ax, eval, ev3] using g 4 a b a
  have a6 : ∀ a, A.mul A.one a = a := by
    intro a; simpa [ax, eval, ev3] using g 5 a a a
  have a7 : ∀ a, A.mul A.zero a = A.zero := by
    intro a; simpa [ax, eval, ev3] using g 6 a a a
  have a8 : ∀ a b c, A.mul a (A.add b c) = A.add (A.mul a b) (A.mul a c) := by
    intro a b c; simpa [ax, eval, ev3] using g 7 a b c
  letI iAdd : Add α := ⟨A.add⟩
  letI iMul : Mul α := ⟨A.mul⟩
  letI iZero : Zero α := ⟨A.zero⟩
  letI iOne : One α := ⟨A.one⟩
  letI inst : CommSemiring α :=
    { add_assoc := a1, zero_add := a3, add_zero := fun a => (a2 a A.zero).trans (a3 a),
      add_comm := a2, mul_assoc := a4, one_mul := a6,
      mul_one := fun a => (a5 a A.one).trans (a6 a),
      zero_mul := a7, mul_zero := fun a => (a5 a A.zero).trans (a7 a),
      left_distrib := a8,
      right_distrib := fun a b c => by
        change A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c)
        rw [a5, a8, a5 c a, a5 c b],
      mul_comm := a5,
      nsmul := nsmulRec, npow := npowRec,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      npow_zero := fun _ => rfl, npow_succ := fun _ _ => rfl }
  have key := hred (fun t => (∀ env : ℕ → ℕ, eval natAlg env t = MvPolynomial.eval env (toPoly t)) ∧
      (∀ env : ℕ → α, eval A env t = MvPolynomial.aeval env (toPoly t)))
    (fun x => ⟨fun env => by simp [eval, toPoly], fun env => by simp [eval, toPoly]⟩)
    ⟨fun env => by simp [eval, toPoly, natAlg], fun env => by simp only [eval, toPoly, map_zero, map_one]; rfl⟩
    ⟨fun env => by simp [eval, toPoly, natAlg], fun env => by simp only [eval, toPoly, map_zero, map_one]; rfl⟩
    (fun s t hs ht => ⟨fun env => by
        simp only [eval, toPoly, map_add]; rw [← hs.1 env, ← ht.1 env]; rfl,
      fun env => by simp only [eval, toPoly, map_add, hs.2 env, ht.2 env]; rfl⟩)
    (fun s t hs ht => ⟨fun env => by
        simp only [eval, toPoly, map_mul]; rw [← hs.1 env, ← ht.1 env]; rfl,
      fun env => by simp only [eval, toPoly, map_mul, hs.2 env, ht.2 env]; rfl⟩)
  have hP : toPoly e.1 = toPoly e.2 := poly_eq fun env => by
    rw [← key.1.1 env, ← key.2.1 env]; exact hnat env
  intro env
  rw [key.1.2 env, key.2.2 env, hP]

end A9MSE

theorem OMA.solution : OMA.R_mse_1855226_R1.H1 := A9MSE.h1
