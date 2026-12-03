import OMAStatements.S_mo_42771

namespace ZetaAux

open SimpleGraph

theorem exit_edge {V : Type*} (G : SimpleGraph V) (S : Set V) :
    ∀ {a c : V} (w : G.Walk a c), a ∈ S → c ∉ S →
      ∃ x y, x ∈ S ∧ y ∉ S ∧ G.Adj x y ∧ s(x, y) ∈ w.edges := by
  intro a c w
  induction w with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons u v z h p ih =>
    intro hu hz
    by_cases hv : v ∈ S
    · obtain ⟨x, y, hx, hy, hxy, hm⟩ := ih hv hz
      exact ⟨x, y, hx, hy, hxy, by simp [hm]⟩
    · exact ⟨u, v, hu, hv, h, by simp⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_42771.main := by
  intro V G I target hT p _ hdisj S hS
  classical
  have key : ∀ v : S, ∃ e : Sym2 V,
      (∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ e = s(a, b)) ∧ e ∈ (p ⟨v.1, hS v.2⟩).edges := by
    intro v
    obtain ⟨x, y, hx, hy, hxy, hm⟩ :=
      ZetaAux.exit_edge G S (p ⟨v.1, hS v.2⟩) v.2 (fun h => hT _ (hS h))
    exact ⟨s(x, y), ⟨x, hx, y, hy, hxy, rfl⟩, hm⟩
  choose f hf1 hf2 using key
  refine ⟨⟨fun v => ⟨f v, hf1 v⟩, ?_⟩⟩
  intro v w hvw
  by_contra hne
  have heq : f v = f w := congrArg Subtype.val hvw
  have hne' : (⟨v.1, hS v.2⟩ : I) ≠ ⟨w.1, hS w.2⟩ :=
    fun h => hne (Subtype.ext (Subtype.mk.inj h))
  have hd := hdisj hne'
  have hv : f v ∈ (p ⟨v.1, hS v.2⟩).edgeSet := hf2 v
  have hw : f v ∈ (p ⟨w.1, hS w.2⟩).edgeSet := by rw [heq]; exact hf2 w
  exact Set.disjoint_left.1 hd hv hw
