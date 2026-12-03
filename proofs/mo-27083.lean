import OMAStatements.S_mo_27083

namespace ZetaAux
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

lemma step {v u x : V} (w : G.Walk v v) (hu : u ∈ w.support) (hux : G.Adj u x) :
    ∃ w' : G.Walk v v, ∀ e : Sym2 V,
      w'.edges.count e = w.edges.count e + (if e = s(u, x) then 2 else 0) := by
  refine ⟨((w.takeUntil u hu).append
    (SimpleGraph.Walk.cons hux (SimpleGraph.Walk.cons hux.symm SimpleGraph.Walk.nil))).append
    (w.dropUntil u hu), ?_⟩
  intro e
  have hw := congrArg (fun p => p.edges.count e) (w.take_spec hu)
  simp only [SimpleGraph.Walk.edges_append, List.count_append] at hw ⊢
  have h2 : (SimpleGraph.Walk.cons hux (SimpleGraph.Walk.cons hux.symm SimpleGraph.Walk.nil)).edges.count e
      = if e = s(u, x) then 2 else 0 := by
    by_cases he : e = s(u, x)
    · subst he
      simp [Sym2.eq_swap]
    · have he' : e ≠ s(x, u) := by rwa [Sym2.eq_swap]
      simp [he, he', eq_comm]
  omega

lemma cross {v : V} (w : G.Walk v v) (hconn : G.Connected) (E : Finset (Sym2 V))
    (hw : ∀ e : Sym2 V, w.edges.count e = if e ∈ E then 2 else 0)
    (e1 : Sym2 V) (he1 : e1 ∈ G.edgeSet) (he1E : e1 ∉ E) :
    ∃ u x, G.Adj u x ∧ s(u, x) ∉ E ∧ u ∈ w.support := by
  by_contra hcon
  push Not at hcon
  have hclosed : ∀ {a y : V} (p : G.Walk a y), a ∈ w.support → y ∈ w.support := by
    intro a y p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      have hE : s(a, b) ∈ E := by
        by_contra hn
        exact hcon a b hab hn ha
      have hpos : 0 < w.edges.count s(a, b) := by
        rw [hw]; simp [hE]
      have hmem : s(a, b) ∈ w.edges := List.count_pos_iff.1 hpos
      exact w.snd_mem_support_of_mem_edges hmem
  revert he1 he1E
  refine Sym2.ind (fun a b => ?_) e1
  intro he1 he1E
  have hab : G.Adj a b := he1
  obtain ⟨p⟩ := hconn.preconnected v a
  have ha : a ∈ w.support := hclosed p w.start_mem_support
  exact hcon a b hab he1E ha

lemma main_aux [Finite V] (hconn : G.Connected) (v : V) :
    ∀ (n : ℕ) (E : Finset (Sym2 V)), (G.edgeSet \ (E : Set (Sym2 V))).ncard = n →
      (∃ w : G.Walk v v, ∀ e : Sym2 V, w.edges.count e = if e ∈ E then 2 else 0) →
      ∃ w : G.Walk v v, ∀ e ∈ G.edgeSet, w.edges.count e = 2 := by
  intro n
  induction n with
  | zero =>
    intro E hn hex
    obtain ⟨w, hw⟩ := hex
    have hempty : G.edgeSet \ (E : Set (Sym2 V)) = ∅ := by
      rw [← Set.ncard_eq_zero (Set.toFinite _)]; exact hn
    refine ⟨w, fun e he => ?_⟩
    have hE : e ∈ (E : Set (Sym2 V)) := by
      by_contra h
      have : e ∈ G.edgeSet \ (E : Set (Sym2 V)) := ⟨he, h⟩
      rw [hempty] at this; exact this
    have hE' : e ∈ E := by simpa using hE
    rw [hw]; simp [hE']
  | succ n ih =>
    intro E hn hex
    obtain ⟨w, hw⟩ := hex
    have hne : (G.edgeSet \ (E : Set (Sym2 V))).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    obtain ⟨e1, he1, he1E⟩ := hne
    have he1E' : e1 ∉ E := by simpa using he1E
    obtain ⟨u, x, hux, huxE, hu⟩ := cross w hconn E hw e1 he1 he1E'
    obtain ⟨w', hw'⟩ := step w hu hux
    refine ih (insert s(u, x) E) ?_ ⟨w', ?_⟩
    · have hmem : s(u, x) ∈ G.edgeSet \ (E : Set (Sym2 V)) := ⟨hux, by simpa using huxE⟩
      have : G.edgeSet \ ((insert s(u, x) E : Finset (Sym2 V)) : Set (Sym2 V))
          = (G.edgeSet \ (E : Set (Sym2 V))) \ {s(u, x)} := by
        ext e; simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]; tauto
      rw [this, Set.ncard_sdiff_singleton_of_mem hmem]; omega
    · intro e
      rw [hw', hw]
      by_cases h1 : e = s(u, x)
      · subst h1; simp [huxE]
      · simp [h1]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_27083.main := by
  intro V _ _ G v hconn
  exact ZetaAux.main_aux hconn v _ ∅ rfl ⟨SimpleGraph.Walk.nil, by intro e; simp⟩
