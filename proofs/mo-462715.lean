import OMAStatements.S_mo_462715

namespace ZetaAux462715

theorem exists_section (p n : ℕ) [Fact p.Prime] {E : Type*} [AddCommGroup E]
    (hp : ∀ x : E, p • x = 0) (π : E →+ (Fin n → ZMod p)) (hπ : Function.Surjective π) :
    ∃ t : (Fin n → ZMod p) →+ E, ∀ x, π (t x) = x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let inst : Module (ZMod p) E := AddCommGroup.zmodModule hp
  obtain ⟨t, ht⟩ := LinearMap.exists_rightInverse_of_surjective (π.toZModLinearMap p)
    (LinearMap.range_eq_top.mpr hπ)
  exact ⟨t.toAddMonoidHom, fun x => by simpa using congrArg (fun f => f x) ht⟩

end ZetaAux462715

theorem OMA.solution : type_of% @OMA.S_mo_462715.main := by
  intro p n _ _ E _ i π hi hker hp s γ hs hγ
  obtain ⟨t, ht⟩ := ZetaAux462715.exists_section p n hp π (fun x => ⟨s x, hs x⟩)
  have hmem : ∀ x, s x - t x ∈ i.range := by
    intro x
    rw [hker]
    simp [AddMonoidHom.mem_ker, ht, hs]
  choose b hb using fun x => (hmem x)
  refine ⟨b, fun x y => ?_⟩
  apply hi
  rw [hγ, map_sub, map_add, hb, hb, hb, map_add]
  abel
