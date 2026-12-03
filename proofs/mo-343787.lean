import OMAStatements.S_mo_343787

namespace ZetaAux
open CategoryTheory OMA.S_mo_343787
open scoped DirectSum

universe u v w

theorem final : ∀ (A : Type u) [AddCommGroup A] (F : Discrete A ⥤ AddCommGrpCat.{v})
    [F.OplaxMonoidal] (C : Type w) [AddCommGroup C] (φ : ∀ a : A, Fiber F a →+ C),
    (∀ (a b : A) (t : Fiber F (a + b)),
      φ (a + b) t = φ a (split F a b t).1 + φ b (split F a b t).2) ↔
    ∃! L : Tensor F →+ C, ∀ (a : A) (t : Fiber F a), L (inclusion F a t) = φ a t := by
  intro A _ F _ C _ φ
  classical
  have hrel : ∀ (a b : A) (t : Fiber F (a + b)),
      (DirectSum.of (Fiber F) (a + b) t -
      (DirectSum.of (Fiber F) a (split F a b t).1 +
        DirectSum.of (Fiber F) b (split F a b t).2)) ∈ relationSubgroup F := by
    intro a b t
    unfold relationSubgroup
    exact AddSubgroup.subset_closure ⟨a, b, t, rfl⟩
  have hincl : ∀ (a : A) (t : Fiber F a), inclusion F a t = (QuotientAddGroup.mk (DirectSum.of (Fiber F) a t) : Tensor F) := by
    intro a t
    rfl
  constructor
  · intro h
    let Φ : (⨁ a : A, Fiber F a) →+ C := DirectSum.toAddMonoid φ
    have hΦ : relationSubgroup F ≤ Φ.ker := by
      unfold relationSubgroup
      rw [AddSubgroup.closure_le]
      rintro g ⟨a, b, t, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, Φ, DirectSum.toAddMonoid_of]
      rw [h a b t]
      abel
    refine ⟨QuotientAddGroup.lift _ Φ hΦ, ?_, ?_⟩
    · intro a t
      rw [hincl]
      simp [Φ]
    · intro L' hL'
      apply QuotientAddGroup.addMonoidHom_ext
      apply DirectSum.addHom_ext
      intro a t
      simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      rw [QuotientAddGroup.lift_mk]
      rw [← hincl a t, hL' a t]
      simp [Φ]
  · rintro ⟨L, hL, -⟩ a b t
    have h1 : inclusion F (a + b) t = inclusion F a (split F a b t).1 + inclusion F b (split F a b t).2 := by
      rw [hincl, hincl, hincl, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem]
      exact hrel a b t
    rw [← hL, h1, map_add, hL, hL]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_343787.main := ZetaAux.final
