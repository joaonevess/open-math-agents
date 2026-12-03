import OMAStatements.S_mo_392320
import Mathlib

namespace ZetaAux
open Polynomial

lemma red_iff (f : ℚ[X]) (K : Type) [Field K] [Algebra ℚ K] (hf : f.natDegree = 3) :
    ¬ Irreducible (f.map (algebraMap ℚ K)) ↔ ∃ x : K, aeval x f = 0 := by
  have hd : (f.map (algebraMap ℚ K)).natDegree = 3 := by rw [natDegree_map]; exact hf
  have hne : f.map (algebraMap ℚ K) ≠ 0 := by
    intro h; rw [h] at hd; simp at hd
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
    refine ⟨x, ?_⟩
    rw [mem_roots hne, IsRoot, eval_map_algebraMap] at hx
    exact hx
  · rintro ⟨x, hx⟩ h0
    have : x ∈ (f.map (algebraMap ℚ K)).roots := by
      rw [mem_roots hne, IsRoot, eval_map_algebraMap]
      exact hx
    rw [h0] at this
    simp at this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgi
  have : Fact (Irreducible g) := ⟨hgi⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  refine (ZetaAux.red_iff f (AdjoinRoot g) hf).trans ?_
  constructor
  · rintro ⟨x, hx⟩
    by_cases hfi : Irreducible f
    · right
      have : Fact (Irreducible f) := ⟨hfi⟩
      let φ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
        AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (AdjoinRoot g)) x
          (by simpa [Polynomial.aeval_def] using hx)
      have hinj : Function.Injective φ := φ.toRingHom.injective
      have hdim : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
        rw [(AdjoinRoot.powerBasis hf0).finrank, (AdjoinRoot.powerBasis hg0).finrank,
          AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_dim, hf, hg]
      have : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
      have : FiniteDimensional ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := φ.toLinearMap)).mp hinj
      exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
    · left
      exact hfi
  · rintro (hfi | he)
    · have h1 := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (p := f)
        (by omega) (by omega)).not.mp hfi
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h1
      have h2 : f.eval a = 0 := (Polynomial.mem_roots hf0).mp ha
      refine ⟨algebraMap ℚ (AdjoinRoot g) a, ?_⟩
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, h2, map_zero]
    · obtain ⟨e⟩ := he
      refine ⟨e (AdjoinRoot.root f), ?_⟩
      have h1 := Polynomial.aeval_algHom_apply e.toAlgHom (AdjoinRoot.root f) f
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero] at h1
      exact h1
