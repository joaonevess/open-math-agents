import OMAStatements.S_mo_76825

namespace ZetaAux76825

open SimpleGraph OMA.S_mo_76825

lemma dist_sup_edge {V : Type} (G : SimpleGraph V) (hG : G.Connected) (u v : V)
    (x y : V) :
    (G ⊔ edge u v).dist x y = shortcutDistance G.dist (u, v) x y := by
  have hG' : (G ⊔ edge u v).Connected := hG.mono le_sup_left
  have hadj : (G ⊔ edge u v).Adj u v ∨ u = v := by
    by_cases h : u = v
    · exact Or.inr h
    · left
      rw [sup_adj, edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, h⟩
  -- lower bound: every walk is at least as long as the formula
  have lower : ∀ (a b : V) (w : (G ⊔ edge u v).Walk a b),
      shortcutDistance G.dist (u, v) a b ≤ w.length := by
    intro a b w
    induction w with
    | nil =>
      simp only [shortcutDistance, SimpleGraph.dist_self]
      omega
    | @cons a c b h w' ih =>
      simp only [shortcutDistance, Walk.length_cons] at ih ⊢
      rw [sup_adj, edge_adj] at h
      rcases h with h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hne⟩
      · have h1 : G.dist a c ≤ 1 := by
          have := SimpleGraph.dist_le (Walk.cons h Walk.nil)
          simpa using this
        have t1 := hG.dist_triangle (u := a) (v := c) (w := b)
        have t2 := hG.dist_triangle (u := a) (v := c) (w := u)
        have t3 := hG.dist_triangle (u := a) (v := c) (w := v)
        have c1 := G.dist_comm (u := c) (v := u)
        have c2 := G.dist_comm (u := c) (v := v)
        omega
      · simp only [SimpleGraph.dist_self] at ih ⊢
        have c1 := G.dist_comm (u := a) (v := c)
        omega
      · simp only [SimpleGraph.dist_self] at ih ⊢
        have c1 := G.dist_comm (u := a) (v := c)
        omega
  have mono : ∀ a b, (G ⊔ edge u v).dist a b ≤ G.dist a b := by
    intro a b
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    rw [← hp]
    exact (SimpleGraph.dist_le (p.mapLe le_sup_left)).trans (by simp)
  have huv' : (G ⊔ edge u v).dist u v ≤ 1 := by
    rcases hadj with h | h
    · simpa using SimpleGraph.dist_le (Walk.cons h Walk.nil)
    · subst h; simp
  apply le_antisymm
  · unfold shortcutDistance
    dsimp only
    have t1 := hG'.dist_triangle (u := x) (v := u) (w := v)
    have t2 := hG'.dist_triangle (u := x) (v := v) (w := y)
    have t3 := hG'.dist_triangle (u := x) (v := v) (w := u)
    have t4 := hG'.dist_triangle (u := x) (v := u) (w := y)
    have c1 := (G ⊔ edge u v).dist_comm (u := v) (v := u)
    have m1 := mono x y
    have m2 := mono x u
    have m3 := mono v y
    have m4 := mono x v
    have m5 := mono u y
    omega
  · obtain ⟨p, hp⟩ := hG'.exists_walk_length_eq_dist x y
    rw [← hp]
    exact lower x y p

end ZetaAux76825

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG shortcuts
  induction shortcuts generalizing G with
  | nil => intro _; rfl
  | cons uv rest ih =>
    intro h
    have hrest : ∀ w ∈ rest, w.1 ≠ w.2 := fun w hw => h w (List.mem_cons_of_mem _ hw)
    simp only [List.foldl_cons]
    have hG' : (OMA.S_mo_76825.addShortcut G uv).Connected := hG.mono le_sup_left
    rw [ih (OMA.S_mo_76825.addShortcut G uv) hG' hrest]
    congr 1
    funext x y
    exact ZetaAux76825.dist_sup_edge G hG uv.1 uv.2 x y
