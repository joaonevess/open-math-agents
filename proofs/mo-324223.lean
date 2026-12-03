import OMAStatements.S_mo_324223

namespace ZetaAux
open OMA.S_mo_324223

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

lemma inl_of {e : Vertex G → Vertex H} (he0 : e none = none)
    (he : ∀ x y, arc G x y ↔ arc H (e x) (e y)) (u : V) :
    ∃ w : W, e (some (.inl u)) = some (.inl w) := by
  have h := (he none (some (.inl u))).1 trivial
  rw [he0] at h
  rcases hy : e (some (.inl u)) with _ | (w | q)
  · rw [hy] at h
    exact absurd h (by simp [arc])
  · exact ⟨w, rfl⟩
  · rw [hy] at h
    exact absurd h (by simp [arc])

lemma inr_of {e : Vertex G ≃ Vertex H} (he0 : e none = none)
    (he : ∀ x y, arc G x y ↔ arc H (e x) (e y)) (p : {p : V × V // G.Adj p.1 p.2}) :
    ∃ q : {p : W × W // H.Adj p.1 p.2}, e (some (.inr p)) = some (.inr q) := by
  have h := he none (some (.inr p))
  rw [he0] at h
  have hn : e (some (.inr p)) ≠ none := by
    intro h'
    rw [← he0] at h'
    have := e.injective h'
    simp at this
  rcases hy : e (some (.inr p)) with _ | (w | q)
  · exact absurd hy hn
  · rw [hy] at h
    exact absurd (h.2 trivial) (by simp [arc])
  · exact ⟨q, rfl⟩

lemma adj_fwd {e : Vertex G ≃ Vertex H} (he0 : e none = none)
    (he : ∀ x y, arc G x y ↔ arc H (e x) (e y)) (f : V → W)
    (hf : ∀ u, e (some (.inl u)) = some (.inl (f u))) (finj : Function.Injective f)
    {u v : V} (h : G.Adj u v) : H.Adj (f u) (f v) := by
  obtain ⟨q, hq⟩ := inr_of he0 he ⟨(u, v), h⟩
  have h1 := (he (some (.inl u)) (some (.inr ⟨(u, v), h⟩))).1 (Or.inl rfl)
  have h2 := (he (some (.inl v)) (some (.inr ⟨(u, v), h⟩))).1 (Or.inr rfl)
  rw [hf, hq] at h1
  rw [hf, hq] at h2
  have hne : f u ≠ f v := fun h' => h.ne (finj h')
  change f u = q.1.1 ∨ f u = q.1.2 at h1
  change f v = q.1.1 ∨ f v = q.1.2 at h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]; exact q.2
  · rw [h1, h2]; exact q.2.symm
  · exact absurd (h1.trans h2.symm) hne

end ZetaAux

open OMA.S_mo_324223 in
theorem OMA.solution : type_of% @OMA.S_mo_324223.main := by
  refine ⟨?_, ?_⟩
  · intro V _ G _
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | (u | p)) (_ | (v | q)) h <;> simp [arc, level] at h ⊢
    · rintro (_ | (u | p))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl trivial)
      · exact Or.inr (Or.inr ⟨some (.inl p.1.1), trivial, Or.inl rfl⟩)
    · have h := Fintype.card_subtype_le (α := V × V) (fun p => G.Adj p.1 p.2)
      simp only [Fintype.card_prod] at h
      simp only [Fintype.card_option, Fintype.card_sum]
      nlinarith
  · intro V W G H
    constructor
    · rintro ⟨φ⟩
      let eP : {p : V × V // G.Adj p.1 p.2} ≃ {p : W × W // H.Adj p.1 p.2} :=
        Equiv.subtypeEquiv (Equiv.prodCongr φ.toEquiv φ.toEquiv) (fun p => φ.map_adj_iff.symm)
      refine ⟨Equiv.optionCongr (Equiv.sumCongr φ.toEquiv eP), rfl, ?_⟩
      rintro (_ | (u | p)) (_ | (v | q))
      · simp [arc]
      · simp [arc]
      · simp [arc]
      · simp [arc]
      · simp [arc]
      · exact or_congr (φ.toEquiv.injective.eq_iff).symm (φ.toEquiv.injective.eq_iff).symm
      · simp [arc]
      · simp [arc]
      · simp [arc]
    · rintro ⟨e, he0, he⟩
      obtain ⟨f, hf⟩ : ∃ f : V → W, ∀ u, e (some (.inl u)) = some (.inl (f u)) :=
        ⟨fun u => (ZetaAux.inl_of he0 he u).choose,
          fun u => (ZetaAux.inl_of he0 he u).choose_spec⟩
      have he0' : e.symm none = none := by
        rw [Equiv.symm_apply_eq]
        exact he0.symm
      have he' : ∀ x y, arc H x y ↔ arc G (e.symm x) (e.symm y) := by
        intro x y
        simpa using (he (e.symm x) (e.symm y)).symm
      obtain ⟨g, hg⟩ : ∃ g : W → V, ∀ w, e.symm (some (.inl w)) = some (.inl (g w)) :=
        ⟨fun w => (ZetaAux.inl_of he0' he' w).choose,
          fun w => (ZetaAux.inl_of he0' he' w).choose_spec⟩
      have hgf : ∀ u, g (f u) = u := by
        intro u
        have h1 : e.symm (some (.inl (f u))) = some (.inl u) := by
          rw [← hf u]
          exact e.symm_apply_apply _
        rw [hg] at h1
        simpa using h1
      have hfg : ∀ w, f (g w) = w := by
        intro w
        have h1 : e (some (.inl (g w))) = some (.inl w) := by
          rw [← hg w]
          exact e.apply_symm_apply _
        rw [hf] at h1
        simpa using h1
      have hfi : Function.Injective f := Function.LeftInverse.injective hgf
      have hgi : Function.Injective g := Function.LeftInverse.injective hfg
      refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_⟩⟩
      intro u v
      constructor
      · intro h
        have := ZetaAux.adj_fwd he0' he' g hg hgi h
        simpa [hgf] using this
      · exact ZetaAux.adj_fwd he0 he f hf hfi
