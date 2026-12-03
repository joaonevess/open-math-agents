import OMAStatements.S_mo_285569
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285569.main := by
  letI : TopologicalSpace ℕ := Topology.upperSet ℕ
  haveI : Topology.IsUpperSet ℕ := ⟨rfl⟩
  have mono_of_cont : ∀ g : ℕ → ℕ, Continuous g → Monotone g := fun g hg =>
    Topology.IsUpperSet.monotone_iff_continuous.mpr hg
  have cont_of_mono : ∀ g : ℕ → ℕ, Monotone g → Continuous g := fun g hg =>
    Topology.IsUpperSet.monotone_iff_continuous.mp hg
  refine ⟨ℕ, inferInstance, inferInstance, ?_, ?_⟩
  · intro f
    have h1 := mono_of_cont f f.continuous
    have h2 := mono_of_cont f.symm f.symm.continuous
    let e : ℕ ≃o ℕ := ⟨f.toEquiv, fun {a b} => ⟨fun h => by simpa using h2 h, fun h => h1 h⟩⟩
    have : e = OrderIso.refl ℕ := Subsingleton.elim _ _
    ext n
    exact congrArg (fun o : ℕ ≃o ℕ => o n) this
  · intro x y
    refine ⟨Set.Ici x, Set.Ici y, Set.mem_Ici.mpr le_rfl, Set.mem_Ici.mpr le_rfl,
      (Topology.IsUpperSet.isOpen_iff_isUpperSet).mpr (isUpperSet_Ici x),
      (Topology.IsUpperSet.isOpen_iff_isUpperSet).mpr (isUpperSet_Ici y), ?_⟩
    have mx : Monotone (fun n : ℕ => n - x + y) := fun a b hab => by simp only; omega
    have my : Monotone (fun n : ℕ => n - y + x) := fun a b hab => by simp only; omega
    refine ⟨{ toFun := fun a => ⟨a.1 - x + y, by have := a.2; simp only [Set.mem_Ici] at this ⊢; omega⟩
              invFun := fun b => ⟨b.1 - y + x, by have := b.2; simp only [Set.mem_Ici] at this ⊢; omega⟩
              left_inv := fun a => by have := a.2; simp only [Set.mem_Ici] at this; ext; simp only; omega
              right_inv := fun b => by have := b.2; simp only [Set.mem_Ici] at this; ext; simp only; omega
              continuous_toFun := continuous_induced_rng.mpr ((cont_of_mono _ mx).comp continuous_subtype_val)
              continuous_invFun := continuous_induced_rng.mpr ((cont_of_mono _ my).comp continuous_subtype_val) }, ?_⟩
    ext
    simp
