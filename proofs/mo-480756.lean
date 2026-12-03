import OMAStatements.S_mo_480756

open CategoryTheory Limits OMA.S_mo_480756

namespace ZetaAux480756

universe u v

theorem part1 (C : Type u) [Category.{v} C] (A B D E : C)
      (p : A ⟶ B) (q : A ⟶ D) (f : B ⟶ E) (g : D ⟶ E) (w : CommSq p q f g) :
      IsPullback p q f g ↔ ∀ (T : C) (b : T ⟶ D), Function.Bijective (fiberMap w b) := by
  constructor
  · intro h T b
    constructor
    · rintro ⟨a1, h1⟩ ⟨a2, h2⟩ he
      have he' : a1 ≫ p = a2 ≫ p := congrArg Subtype.val he
      apply Subtype.ext
      exact h.hom_ext he' (h1.trans h2.symm)
    · rintro ⟨a', ha'⟩
      refine ⟨⟨h.lift a' b ha', h.lift_snd _ _ _⟩, ?_⟩
      apply Subtype.ext
      exact h.lift_fst _ _ _
  · intro H
    refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk w.w
      (fun s => (Classical.choose ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩)).1) ?_ ?_ ?_)
    · intro s
      have := Classical.choose_spec ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩)
      exact congrArg Subtype.val this
    · intro s
      exact (Classical.choose ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩)).2
    · intro s m hm1 hm2
      have := Classical.choose_spec ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩)
      have h2 := (H s.pt s.snd).1 (a₁ := ⟨m, hm2⟩) (a₂ := Classical.choose ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩))
        (Subtype.ext (by exact hm1.trans (congrArg Subtype.val this).symm))
      exact congrArg Subtype.val h2


theorem refine_apply (x : Bool) : refineTopology.hom x = x := rfl

theorem not_cont : ¬ @Continuous Bool Bool ⊤ ⊥ (fun x : Bool => x) := by
  intro hc
  have h1 : @IsOpen Bool ⊤ ((fun x : Bool => x) ⁻¹' {true}) :=
    @Continuous.isOpen_preimage Bool Bool ⊤ ⊥ _ hc {true} trivial
  rcases (TopologicalSpace.isOpen_top_iff _).1 h1 with h2 | h2
  · have : true ∈ ((fun x : Bool => x) ⁻¹' {true}) := rfl
    rw [h2] at this; exact this
  · have : false ∈ (Set.univ : Set Bool) := trivial
    rw [← h2] at this
    exact absurd this (by simp)

theorem not_pullback : ¬ IsPullback refineTopology refineTopology (𝟙 indiscreteBool) (𝟙 indiscreteBool) := by
  intro h
  have : IsIso refineTopology := h.isIso_fst_of_isIso
  have hinv := (inv refineTopology).hom.continuous
  have hfun : ∀ x : Bool, (inv refineTopology).hom x = x := by
    intro x
    have := congrArg (fun φ => φ.hom x) (IsIso.inv_hom_id refineTopology)
    exact this
  apply not_cont
  have e : (fun x : Bool => x) = ⇑(inv refineTopology).hom := funext fun x => (hfun x).symm
  rw [e]; exact hinv

theorem sq_comm : CommSq refineTopology refineTopology (𝟙 indiscreteBool) (𝟙 indiscreteBool) :=
  ⟨by simp⟩

theorem punit_bij (w : CommSq refineTopology refineTopology (𝟙 indiscreteBool) (𝟙 indiscreteBool))
    (b : TopCat.of PUnit ⟶ indiscreteBool) : Function.Bijective (fiberMap w b) := by
  constructor
  · rintro ⟨a1, h1⟩ ⟨a2, h2⟩ he
    have he' : a1 ≫ refineTopology = a2 ≫ refineTopology := congrArg Subtype.val he
    apply Subtype.ext
    ext x
    have := congrArg (fun φ => φ.hom x) he'
    exact this
  · rintro ⟨c, hc⟩
    have hcb : c = b := by simpa using hc
    let a : TopCat.of PUnit ⟶ discreteBool :=
      @TopCat.ofHom PUnit Bool _ ⊥ (@ContinuousMap.mk PUnit Bool _ ⊥ (fun x => b.hom x)
        (by exact continuous_of_discreteTopology))
    have hab : a ≫ refineTopology = b := by
      ext x
      rfl
    refine ⟨⟨a, hab⟩, ?_⟩
    apply Subtype.ext
    show a ≫ refineTopology = c
    rw [hab, hcb]

end ZetaAux480756

theorem OMA.solution : type_of% @OMA.S_mo_480756.main :=
  ⟨fun C _ A B D E p q f g w => ZetaAux480756.part1 C A B D E p q f g w,
   ⟨ZetaAux480756.sq_comm, fun b => ZetaAux480756.punit_bij _ b, ZetaAux480756.not_pullback⟩⟩
