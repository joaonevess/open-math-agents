import OMAStatements.S_mo_472465

theorem OMA.solution : type_of% @OMA.S_mo_472465.main := by
  intro I S _ _ _ _ A B m k hA hB
  constructor
  · rintro ⟨x, hx⟩
    choose ι κ hι hκ using hx
    refine ⟨fun v => (ι v.1 v.2, κ v.1 v.2), ?_, ?_, ?_⟩
    · intro c
      exact (hι c).1
    · intro c
      exact (hκ c).1
    · intro p
      have hmem : ∀ v : {v : (c : Fin m) × Fin (k c) // (fun v : (c : Fin m) × Fin (k c) =>
          (ι v.1 v.2, κ v.1 v.2)) v = p}, x v.1 ∈ A p.1 ∩ B p.2 := by
        rintro ⟨⟨c, d⟩, hv⟩
        have h1 : ι c d = p.1 := congrArg Prod.fst hv
        have h2 : κ c d = p.2 := congrArg Prod.snd hv
        refine Finset.mem_inter.2 ⟨?_, ?_⟩
        · rw [← h1]; exact (hι c).2 d
        · rw [← h2]; exact (hκ c).2 d
      have hinj : Function.Injective (fun v => (⟨x v.1, hmem v⟩ : ↥(A p.1 ∩ B p.2))) := by
        intro v w hvw
        exact Subtype.ext (x.injective (congrArg Subtype.val hvw))
      have := Fintype.card_le_of_injective _ hinj
      rwa [Fintype.card_coe] at this
  · rintro ⟨cell, h1, h2, h3⟩
    have hcard : ∀ p : I × I, Fintype.card {v // cell v = p} ≤ Fintype.card ↥(A p.1 ∩ B p.2) := by
      intro p
      exact (h3 p).trans_eq (Fintype.card_coe _).symm
    let e : ∀ p : I × I, {v // cell v = p} ↪ ↥(A p.1 ∩ B p.2) :=
      fun p => (Function.Embedding.nonempty_of_card_le (hcard p)).some
    have key : ∀ (p p' : I × I), p = p' → ∀ (a : {w // cell w = p}) (b : {w // cell w = p'}),
        ((e p a : ↥(A p.1 ∩ B p.2)) : S) = ((e p' b : ↥(A p'.1 ∩ B p'.2)) : S) → a.1 = b.1 := by
      rintro p p' rfl a b hab
      exact congrArg Subtype.val ((e p).injective (Subtype.ext hab))
    have hxinj : Function.Injective
        (fun v : (c : Fin m) × Fin (k c) => ((e (cell v) ⟨v, rfl⟩ : ↥(A (cell v).1 ∩ B (cell v).2)) : S)) := by
      intro v v' hvv
      have hv := (Finset.mem_inter.1 (e (cell v) ⟨v, rfl⟩).2)
      have hv' := (Finset.mem_inter.1 (e (cell v') ⟨v', rfl⟩).2)
      have hvv' : ((e (cell v) ⟨v, rfl⟩ : ↥(A (cell v).1 ∩ B (cell v).2)) : S) =
          ((e (cell v') ⟨v', rfl⟩ : ↥(A (cell v').1 ∩ B (cell v').2)) : S) := hvv
      have hp1 : (cell v).1 = (cell v').1 := by
        by_contra hne
        have hd := Finset.disjoint_left.1 (hA hne) hv.1
        rw [hvv'] at hd
        exact hd hv'.1
      have hp2 : (cell v).2 = (cell v').2 := by
        by_contra hne
        have hd := Finset.disjoint_left.1 (hB hne) hv.2
        rw [hvv'] at hd
        exact hd hv'.2
      exact key _ _ (Prod.ext hp1 hp2) ⟨v, rfl⟩ ⟨v', rfl⟩ hvv'
    refine ⟨⟨_, hxinj⟩, fun c => ⟨fun d => (cell ⟨c, d⟩).1, fun d => (cell ⟨c, d⟩).2, ⟨h1 c, ?_⟩, ⟨h2 c, ?_⟩⟩⟩
    · intro d
      exact (Finset.mem_inter.1 (e (cell ⟨c, d⟩) ⟨⟨c, d⟩, rfl⟩).2).1
    · intro d
      exact (Finset.mem_inter.1 (e (cell ⟨c, d⟩) ⟨⟨c, d⟩, rfl⟩).2).2
