import OMAStatements.S_mo_182878

namespace ZetaAux182878

open OMA.S_mo_182878

lemma hit {n : ℕ} (B : Finset (Finset (Fin n))) (s : Finset (Fin n))
    (hs : s ∈ candidates B) : ∀ b ∈ B, ¬ b ⊆ sᶜ := by
  obtain ⟨c, hc, rfl⟩ := hs
  intro b hb hsub
  have h1 : c ⟨b, hb⟩ ∈ B.attach.image c :=
    Finset.mem_image.2 ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
  have h2 : c ⟨b, hb⟩ ∈ (B.attach.image c)ᶜ := hsub (hc ⟨b, hb⟩)
  exact (Finset.mem_compl.1 h2) h1

lemma exists_cand {n : ℕ} (B : Finset (Finset (Fin n))) (y : Finset (Fin n))
    (hy : ∀ b ∈ B, ¬ b ⊆ y) : ∃ s ∈ candidates B, s ⊆ yᶜ := by
  classical
  have h : ∀ b : B, ∃ i, i ∈ b.val ∧ i ∉ y := by
    intro b
    have := hy b.val b.property
    rw [Finset.not_subset] at this
    exact this
  choose c hc1 hc2 using h
  refine ⟨B.attach.image c, ⟨c, hc1, rfl⟩, ?_⟩
  intro i hi
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hi
  exact Finset.mem_compl.2 (hc2 b)

end ZetaAux182878

theorem OMA.solution : type_of% @OMA.S_mo_182878.main := by
  intro n B x
  constructor
  · rintro ⟨H1, H2⟩
    have key : ∀ s ∈ OMA.S_mo_182878.candidates B, s ⊆ xᶜ → s = xᶜ := by
      intro s hs hsx
      have hy := ZetaAux182878.hit B s hs
      have hxs : x ⊆ sᶜ := by
        intro i hi
        exact Finset.mem_compl.2 (fun his => Finset.mem_compl.1 (hsx his) hi)
      have := H2 sᶜ hxs hy
      rw [← this, compl_compl]
    obtain ⟨s, hs, hsx⟩ := ZetaAux182878.exists_cand B x H1
    have := key s hs hsx
    rw [this] at hs
    exact ⟨hs, key⟩
  · rintro ⟨R1, R2⟩
    refine ⟨?_, ?_⟩
    · have := ZetaAux182878.hit B _ R1
      simpa using this
    · intro y hxy hy
      obtain ⟨s, hs, hsy⟩ := ZetaAux182878.exists_cand B y hy
      have hsx : s ⊆ xᶜ := hsy.trans (Finset.compl_subset_compl.2 hxy)
      have := R2 s hs hsx
      rw [this] at hsy
      have h3 : y ⊆ x := by
        have := Finset.compl_subset_compl.1 hsy
        simpa using this
      exact Finset.Subset.antisymm h3 hxy
