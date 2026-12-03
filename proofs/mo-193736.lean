import OMAStatements.S_mo_193736

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_193736.main := by
  intro C _ D X Y Z geometric pr act π τ hπ hτ hor
  obtain ⟨hπinv, hπuniv⟩ := hπ
  obtain ⟨hτinv, hτuniv⟩ := hτ
  obtain ⟨u, hu, -⟩ := hπuniv Z τ hτinv
  obtain ⟨v, hv, -⟩ := hτuniv Y π hπinv
  have huv : u ≫ v = 𝟙 Y := by
    obtain ⟨w, -, hw⟩ := hπuniv Y π hπinv
    have h1 : u ≫ v = w := hw _ (by show π ≫ (u ≫ v) = π; rw [← Category.assoc, hu, hv])
    have h2 : 𝟙 Y = w := hw _ (by show π ≫ 𝟙 Y = π; simp)
    rw [h1, h2]
  have hvu : v ≫ u = 𝟙 Z := by
    obtain ⟨w, -, hw⟩ := hτuniv Z τ hτinv
    have h1 : v ≫ u = w := hw _ (by show τ ≫ (v ≫ u) = τ; rw [← Category.assoc, hv, hu])
    have h2 : 𝟙 Z = w := hw _ (by show τ ≫ 𝟙 Z = τ; simp)
    rw [h1, h2]
  let e : Y ≅ Z := ⟨u, v, huv, hvu⟩
  refine ⟨?_, e, hu, ?_⟩
  · intro T hT x y
    rw [← hor T hT x y]
    constructor
    · intro h
      have : x ≫ π ≫ u = y ≫ π ≫ u := by
        rw [← Category.assoc, ← Category.assoc, h]
      rwa [hu] at this
    · intro h
      have : x ≫ τ ≫ v = y ≫ τ ≫ v := by
        rw [← Category.assoc, ← Category.assoc, h]
      rwa [hv] at this
  · intro e' he'
    obtain ⟨w, -, hw⟩ := hπuniv Z τ hτinv
    have h1 : e'.hom = w := hw _ he'
    have h2 : u = w := hw _ hu
    exact Iso.ext (h1.trans h2.symm)
