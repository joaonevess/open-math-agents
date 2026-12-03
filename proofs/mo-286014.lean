import OMAStatements.S_mo_286014

namespace ZetaAux
open OMA.S_mo_286014

theorem subst_eval_bounded {n : ℕ} {L : Type} [Lattice L] [BoundedOrder L] (v : Fin n → L)
    (u : Word (BoundedVar n)) :
    (u.substitute clamp).eval (boundedVal v) = u.eval (boundedVal v) := by
  induction u with
  | var i =>
    rcases i with _ | _ | i
    · simp [Word.substitute, Word.eval, clamp, boundedVal]
    · simp [Word.substitute, Word.eval, clamp, boundedVal]
    · simp [Word.substitute, Word.eval, clamp, boundedVal]
  | meet s t ihs iht => simp only [Word.substitute, Word.eval, ihs, iht]
  | join s t ihs iht => simp only [Word.substitute, Word.eval, ihs, iht]

theorem fwd (n : ℕ) (rels : List (Word (BoundedVar n) × Word (BoundedVar n)))
    (s t : Word (BoundedVar n)) (h : BoundedConsequence n rels s t) :
    Consequence n (rels.map fun p => (p.1.substitute clamp, p.2.substitute clamp))
      (s.substitute clamp) (t.substitute clamp) := by
  intro L _ v hrel
  haveI : Fact (v none ⊓ v (some none) ≤ v none ⊔ v (some none)) := ⟨inf_le_sup⟩
  let w : Fin n → Set.Icc (v none ⊓ v (some none)) (v none ⊔ v (some none)) := fun i =>
    ⟨(v none ⊓ v (some none)) ⊔ (v (some (some i)) ⊓ (v none ⊔ v (some none))),
      le_sup_left, sup_le inf_le_sup inf_le_right⟩
  have hcoe : ∀ u : Word (BoundedVar n),
      ((u.eval (boundedVal w) : Set.Icc (v none ⊓ v (some none)) (v none ⊔ v (some none))) : L)
        = (u.substitute clamp).eval v := by
    intro u
    induction u with
    | var i =>
      rcases i with _ | _ | i
      · rfl
      · rfl
      · rfl
    | meet s t ihs iht =>
      show ((s.eval (boundedVal w) : Set.Icc _ _) : L) ⊓ ((t.eval (boundedVal w) : Set.Icc _ _) : L)
        = _
      rw [ihs, iht]; rfl
    | join s t ihs iht =>
      show ((s.eval (boundedVal w) : Set.Icc _ _) : L) ⊔ ((t.eval (boundedVal w) : Set.Icc _ _) : L)
        = _
      rw [ihs, iht]; rfl
  have hr : ∀ p ∈ rels, p.1.eval (boundedVal w) = p.2.eval (boundedVal w) := by
    intro p hp
    apply Subtype.ext
    rw [hcoe, hcoe]
    exact hrel _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  have h1 := h (Set.Icc (v none ⊓ v (some none)) (v none ⊔ v (some none))) w hr
  have h2 := congrArg Subtype.val h1
  rwa [hcoe, hcoe] at h2

theorem bwd (n : ℕ) (rels : List (Word (BoundedVar n) × Word (BoundedVar n)))
    (s t : Word (BoundedVar n))
    (h : Consequence n (rels.map fun p => (p.1.substitute clamp, p.2.substitute clamp))
      (s.substitute clamp) (t.substitute clamp)) : BoundedConsequence n rels s t := by
  intro L _ _ v hrel
  have h1 := h L (boundedVal v) (by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    show (q.1.substitute clamp).eval (boundedVal v) = (q.2.substitute clamp).eval (boundedVal v)
    rw [subst_eval_bounded, subst_eval_bounded]
    exact hrel q hq)
  rwa [subst_eval_bounded, subst_eval_bounded] at h1

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_286014.main :=
  fun n rels s t => ⟨ZetaAux.fwd n rels s t, ZetaAux.bwd n rels s t⟩
