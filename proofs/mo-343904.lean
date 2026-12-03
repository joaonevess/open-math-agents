import OMAStatements.S_mo_343904

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_343904.main := by
  refine ⟨SingleObj ℤˣ, SingleObj ℤˣ, SingleObj ℤˣ, inferInstance, inferInstance, inferInstance,
    (Functor.const (SingleObj ℤˣ)).obj (SingleObj.star ℤˣ),
    (Functor.const (SingleObj ℤˣ)).obj (SingleObj.star ℤˣ), ?_⟩
  intro hinj
  let e : SingleObj.star ℤˣ ≅ SingleObj.star ℤˣ :=
    { hom := (-1 : ℤˣ), inv := (-1 : ℤˣ),
      hom_inv_id := by show (-1 : ℤˣ) * (-1) = 1; decide,
      inv_hom_id := by show (-1 : ℤˣ) * (-1) = 1; decide }
  let p : OMA.S_mo_343904.PullObj ((Functor.const (SingleObj ℤˣ)).obj (SingleObj.star ℤˣ))
      ((Functor.const (SingleObj ℤˣ)).obj (SingleObj.star ℤˣ)) :=
    ⟨SingleObj.star ℤˣ, SingleObj.star ℤˣ, Iso.refl _⟩
  let q : OMA.S_mo_343904.PullObj ((Functor.const (SingleObj ℤˣ)).obj (SingleObj.star ℤˣ))
      ((Functor.const (SingleObj ℤˣ)).obj (SingleObj.star ℤˣ)) :=
    ⟨SingleObj.star ℤˣ, SingleObj.star ℤˣ, e⟩
  let inv : Quot (OMA.S_mo_343904.PullRel (F := (Functor.const (SingleObj ℤˣ)).obj (SingleObj.star ℤˣ))
      (G := (Functor.const (SingleObj ℤˣ)).obj (SingleObj.star ℤˣ))) → ℤˣ :=
    Quot.lift (fun p => (p.edge.hom : ℤˣ)) (by
      rintro a b ⟨f, g, h⟩
      have h' : (b.edge.hom : ℤˣ) = a.edge.hom := by simpa using h
      exact h'.symm)
  have hq : Quot.mk _ p = Quot.mk _ q := hinj rfl
  have h1 : (1 : ℤˣ) = -1 := congrArg inv hq
  exact absurd h1 (by decide)
