import OMAStatements.S_mo_85826

namespace ZetaAux

def circ (n d : ℕ) : SimpleGraph (ZMod n ⊕ ZMod n) :=
  SimpleGraph.fromRel (fun a b : ZMod n ⊕ ZMod n =>
    ∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ (j - i).val < d)

lemma adj_lr (n d : ℕ) (i j : ZMod n) :
    (circ n d).Adj (Sum.inl i) (Sum.inr j) ↔ (j - i).val < d := by
  simp [circ, SimpleGraph.fromRel_adj]

lemma adj_rl (n d : ℕ) (i j : ZMod n) :
    (circ n d).Adj (Sum.inr j) (Sum.inl i) ↔ (j - i).val < d := by
  simp [circ, SimpleGraph.fromRel_adj]

lemma adj_ll (n d : ℕ) (i i' : ZMod n) : ¬ (circ n d).Adj (Sum.inl i) (Sum.inl i') := by
  simp [circ, SimpleGraph.fromRel_adj]

lemma adj_rr (n d : ℕ) (j j' : ZMod n) : ¬ (circ n d).Adj (Sum.inr j) (Sum.inr j') := by
  simp [circ, SimpleGraph.fromRel_adj]

lemma val_cast {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) : ((k : ZMod n)).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

lemma cast_inj {n : ℕ} [NeZero n] {k k' : ℕ} (hk : k < n) (hk' : k' < n)
    (h : (k : ZMod n) = (k' : ZMod n)) : k = k' := by
  have := congrArg ZMod.val h
  rwa [val_cast k hk, val_cast k' hk'] at this

lemma deg_inl (n d : ℕ) [NeZero n] (hd : d ≤ n) (i : ZMod n) :
    Nat.card ((circ n d).neighborSet (Sum.inl i)) = d := by
  have hset : (circ n d).neighborSet (Sum.inl i)
      = Set.range (fun k : Fin d => (Sum.inr (i + ((k : ℕ) : ZMod n)) : ZMod n ⊕ ZMod n)) := by
    ext b
    rcases b with i' | j
    · simp only [SimpleGraph.mem_neighborSet, Set.mem_range]
      constructor
      · intro h; exact absurd h (adj_ll n d i i')
      · rintro ⟨k, hk⟩; exact absurd hk (by simp)
    · simp only [SimpleGraph.mem_neighborSet, Set.mem_range, adj_lr]
      constructor
      · intro h
        refine ⟨⟨(j - i).val, h⟩, ?_⟩
        simp [ZMod.natCast_zmod_val]
      · rintro ⟨k, hk⟩
        have hk' : i + ((k : ℕ) : ZMod n) = j := by simpa using hk
        rw [← hk']
        simp only [add_sub_cancel_left]
        rw [val_cast _ (lt_of_lt_of_le k.2 hd)]
        exact k.2
  rw [hset, Nat.card_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro k k' h
  simp only [Sum.inr.injEq, add_right_inj] at h
  exact Fin.ext (cast_inj (lt_of_lt_of_le k.2 hd) (lt_of_lt_of_le k'.2 hd) h)

lemma deg_inr (n d : ℕ) [NeZero n] (hd : d ≤ n) (j : ZMod n) :
    Nat.card ((circ n d).neighborSet (Sum.inr j)) = d := by
  have hset : (circ n d).neighborSet (Sum.inr j)
      = Set.range (fun k : Fin d => (Sum.inl (j - ((k : ℕ) : ZMod n)) : ZMod n ⊕ ZMod n)) := by
    ext b
    rcases b with i | j'
    · simp only [SimpleGraph.mem_neighborSet, Set.mem_range, adj_rl]
      constructor
      · intro h
        refine ⟨⟨(j - i).val, h⟩, ?_⟩
        simp [ZMod.natCast_zmod_val]
      · rintro ⟨k, hk⟩
        have hk' : j - ((k : ℕ) : ZMod n) = i := by simpa using hk
        rw [← hk']
        simp only [sub_sub_cancel]
        rw [val_cast _ (lt_of_lt_of_le k.2 hd)]
        exact k.2
    · simp only [SimpleGraph.mem_neighborSet, Set.mem_range]
      constructor
      · intro h; exact absurd h (adj_rr n d j j')
      · rintro ⟨k, hk⟩; exact absurd hk (by simp)
  rw [hset, Nat.card_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro k k' h
  simp only [Sum.inl.injEq, sub_right_inj] at h
  exact Fin.ext (cast_inj (lt_of_lt_of_le k.2 hd) (lt_of_lt_of_le k'.2 hd) h)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  intro n _ p
  refine ⟨p.map (fun m : Fin (n + 1) => ZetaAux.circ n m.val), fun v => ?_⟩
  rw [PMF.map_comp]
  congr 1
  funext m
  have hd : (m : ℕ) ≤ n := Nat.lt_succ_iff.mp m.2
  rcases v with i | j
  · exact ZetaAux.deg_inl n m hd i
  · exact ZetaAux.deg_inr n m hd j
