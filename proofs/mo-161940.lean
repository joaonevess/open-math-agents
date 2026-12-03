import OMAStatements.S_mo_161940

namespace ZetaCay
open OMA.S_mo_161940

lemma stays_mem {G : Type*} [Group G] (S A : Set G) :
    ∀ (w : List G) (g : G), stays S A g w → g ∈ A
  | [], _, h => h
  | _ :: _, _, h => h.1

lemma word_walk {G : Type*} [Group G] (S A : Set G) :
    ∀ (w : List G) (u v : A), stays S A (u : G) w → (u : G) * w.prod = v →
      ∃ p : ((cayley S).induce A).Walk u v, p.length = w.length := by
  intro w
  induction w with
  | nil =>
    intro u v _ h
    have : u = v := Subtype.ext (by simpa using h)
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons s w ih =>
    intro u v hst hprod
    obtain ⟨_, hl, hst'⟩ := hst
    have hmem : (u : G) * s ∈ A := stays_mem S A w _ hst'
    have hadj : ((cayley S).induce A).Adj u ⟨(u : G) * s, hmem⟩ := by
      show Letter S ((u : G)⁻¹ * ((u : G) * s))
      simpa using hl
    obtain ⟨p, hp⟩ := ih ⟨(u : G) * s, hmem⟩ v hst'
      (by rw [List.prod_cons, ← mul_assoc] at hprod; exact hprod)
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

lemma walk_word {G : Type*} [Group G] (S A : Set G) {u v : A}
    (p : ((cayley S).induce A).Walk u v) :
    ∃ w : List G, stays S A (u : G) w ∧ (u : G) * w.prod = v ∧ w.length = p.length := by
  induction p with
  | @nil a => exact ⟨[], a.2, by simp, rfl⟩
  | @cons a c b h p ih =>
    obtain ⟨w, hst, hprod, hlen⟩ := ih
    refine ⟨((a : G)⁻¹ * (c : G)) :: w, ⟨a.2, by exact h, ?_⟩, ?_, by simp [hlen]⟩
    · rw [mul_inv_cancel_left]; exact hst
    · rw [List.prod_cons, ← mul_assoc, mul_inv_cancel_left]; exact hprod

end ZetaCay

theorem OMA.solution : type_of% @OMA.S_mo_161940.main := by
  intro G _ S A u v
  apply le_antisymm
  · apply le_sInf
    rintro n ⟨w, hst, hprod, rfl⟩
    obtain ⟨p, hp⟩ := ZetaCay.word_walk S A w u v hst hprod
    calc ((OMA.S_mo_161940.cayley S).induce A).edist u v ≤ p.length := SimpleGraph.edist_le p
      _ = _ := by rw [hp]
  · unfold SimpleGraph.edist
    apply le_iInf
    intro p
    obtain ⟨w, hst, hprod, hlen⟩ := ZetaCay.walk_word S A p
    exact sInf_le ⟨w, hst, hprod, by rw [hlen]⟩
