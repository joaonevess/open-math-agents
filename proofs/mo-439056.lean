import OMAStatements.S_mo_439056

namespace ZetaAux439056

open OMA.S_mo_439056

def K2 : Digraph (Fin 2) := ⟨fun i j => i ≠ j⟩

lemma fin2 : ∀ a x y : Fin 2, a ≠ x → a ≠ y → x ≠ y → False := by decide

lemma path_nil (x y : Fin 2) (hxy : x ≠ y) (p : List (Fin 2))
    (h : (x :: (p ++ [y])).Nodup) : p = [] := by
  cases p with
  | nil => rfl
  | cons a l =>
    exfalso
    have hx : x ∉ a :: (l ++ [y]) := (List.nodup_cons.1 h).1
    have ha : a ∉ l ++ [y] := (List.nodup_cons.1 (List.nodup_cons.1 h).2).1
    have e1 : x ≠ a := fun e => hx (by simp [e])
    have e2 : a ≠ y := fun e => ha (by simp [e])
    exact fin2 a x y e1.symm e2 hxy

lemma two_strong_false (B : Set (Fin 2)) (hB : TwoStrong K2 B) (x y : Fin 2) (hx : x ∈ B)
    (hy : y ∈ B) (hxy : x ≠ y) : False := by
  obtain ⟨p, q, hpq, _, hp, hq⟩ := hB x hx y hy hxy
  have h1 := path_nil x y hxy p hp.1
  have h2 := path_nil x y hxy q hq.1
  exact hpq (h1.trans h2.symm)

lemma block_single (B : Set (Fin 2)) (hB : IsBlock K2 B) (x : Fin 2) (hx : x ∈ B) :
    B = {x} := by
  ext y
  constructor
  · intro hy
    by_contra hne
    exact two_strong_false B hB.2.1 x y hx hy (fun e => hne (by simp [e]))
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hx

lemma single_block (x : Fin 2) : IsBlock K2 {x} := by
  refine ⟨⟨x, rfl⟩, ?_, ?_⟩
  · intro s hs t ht hst
    rw [Set.mem_singleton_iff] at hs ht
    exact absurd (hs.trans ht.symm) hst
  · intro C hxC hC
    intro y hy
    by_contra hne
    have hxm : x ∈ C := hxC rfl
    exact two_strong_false C hC x y hxm hy (fun e => hne (Set.mem_singleton_iff.2 e.symm))

lemma not_shared (v : Fin 2) : ¬ IsShared K2 v := by
  rintro ⟨B, C, hB, hC, hne, hvB, hvC⟩
  exact hne ((block_single B hB v hvB).trans (block_single C hC v hvC).symm)

end ZetaAux439056

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439056.main) := by
  intro h
  have hirr : Std.Irrefl ZetaAux439056.K2.Adj := ⟨fun a ha => ha rfl⟩
  have hsc : ∀ s t, Relation.ReflTransGen ZetaAux439056.K2.Adj s t := by
    intro s t
    by_cases e : s = t
    · rw [e]
    · exact Relation.ReflTransGen.single e
  have hT := h (Fin 2) ZetaAux439056.K2 hirr hsc
  have hreach := hT.connected.preconnected
    (Sum.inl ⟨{0}, ZetaAux439056.single_block 0⟩) (Sum.inl ⟨{1}, ZetaAux439056.single_block 1⟩)
  obtain ⟨w⟩ := hreach
  by_cases hl : w.length = 0
  · have := SimpleGraph.Walk.eq_of_length_eq_zero hl
    have h2 := congrArg (fun z => match z with | Sum.inl B => (1 : Fin 2) ∈ B.val | Sum.inr _ => False) this
    simp at h2
  · have hadj := w.adj_getVert_succ (i := 0) (by omega)
    rw [SimpleGraph.Walk.getVert_zero] at hadj
    revert hadj
    generalize w.getVert (0 + 1) = y
    intro hadj
    rcases y with B | v
    · exact hadj
    · exact ZetaAux439056.not_shared v.val v.property
