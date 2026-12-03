import OMAStatements.S_mo_114805

namespace ZetaAux

open OMA.S_mo_114805

variable {A : Type*} [Ring A] [Algebra ℂ A]

def sumTerms (L : List (ℂ × Word A)) : A := (L.map fun p => p.1 • wordProduct p.2).sum

theorem sumTerms_cons (p : ℂ × Word A) (L : List (ℂ × Word A)) :
    sumTerms (p :: L) = p.1 • wordProduct p.2 + sumTerms L := by
  simp [sumTerms]

theorem sumTerms_append (L L' : List (ℂ × Word A)) :
    sumTerms (L ++ L') = sumTerms L + sumTerms L' := by
  simp [sumTerms]

theorem sumTerms_map_cons (x : Fin 2 × A) (L : List (ℂ × Word A)) :
    sumTerms (L.map fun p => (p.1, x :: p.2)) = x.2 * sumTerms L := by
  induction L with
  | nil => simp [sumTerms]
  | cons p L ih =>
    rw [List.map_cons, sumTerms_cons, sumTerms_cons, ih, mul_add]
    simp [wordProduct]

theorem sumTerms_map_scale (c : ℂ) (L : List (ℂ × Word A)) :
    sumTerms (L.map fun p => (c * p.1, p.2)) = c • sumTerms L := by
  induction L with
  | nil => simp [sumTerms]
  | cons p L ih => rw [List.map_cons, sumTerms_cons, sumTerms_cons, ih, smul_add, mul_smul]

theorem expand_eq (φ : A →ₗ[ℂ] ℂ) (w : Word A) :
    sumTerms ((1, w) :: properTerms φ w) = (w.map fun x => x.2 - φ x.2 • (1 : A)).prod := by
  induction w with
  | nil => simp [sumTerms, properTerms, wordProduct]
  | cons x xs ih =>
    have hpt : properTerms φ (x :: xs) = (properTerms φ xs).map (fun p => (p.1, x :: p.2)) ++
        ((1, xs) :: properTerms φ xs).map (fun p => (-φ x.2 * p.1, p.2)) := rfl
    rw [sumTerms_cons, hpt, sumTerms_append, sumTerms_map_cons, sumTerms_map_scale,
      List.map_cons, List.prod_cons, ← ih, sumTerms_cons]
    simp only [wordProduct, List.map_cons, List.prod_cons, one_smul, sub_mul, mul_add,
      smul_add, smul_mul_assoc, neg_smul, one_mul]
    abel

theorem sumTerms_apply (φ : A →ₗ[ℂ] ℂ) (L : List (ℂ × Word A)) :
    φ (sumTerms L) = (L.map fun p => p.1 * φ (wordProduct p.2)).sum := by
  induction L with
  | nil => simp [sumTerms]
  | cons p L ih => rw [sumTerms_cons, map_add, map_smul, ih]; simp

theorem recursion (φ : A →ₗ[ℂ] ℂ) (S : Fin 2 → Subalgebra ℂ A) (h1 : φ 1 = 1) (hf : Free φ S)
    (w : Word A) (hw : w ≠ []) (hc : w.IsChain (fun x y => x.1 ≠ y.1))
    (hm : ∀ p ∈ w, p.2 ∈ S p.1) :
    φ (wordProduct w) = -((properTerms φ w).map (fun p => p.1 * φ (wordProduct p.2))).sum := by
  have h0 := hf (w.map fun p => (p.1, p.2 - φ p.2 • (1 : A))) (by simpa using hw) ?_ ?_
  · have e : wordProduct (w.map fun p => (p.1, p.2 - φ p.2 • (1 : A))) =
        (w.map fun x => x.2 - φ x.2 • (1 : A)).prod := by
      simp [wordProduct, List.map_map, Function.comp_def]
    rw [e, ← expand_eq, sumTerms_apply, List.map_cons, List.sum_cons] at h0
    simp only [one_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · rw [List.isChain_map]
    exact hc
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    refine ⟨Subalgebra.sub_mem _ (hm q hq) (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _), ?_⟩
    simp [h1]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_114805.main := by
  intro A _ _ φ S h1 hf
  refine ⟨fun w hw hc hm => ZetaAux.recursion φ S h1 hf w hw hc hm, ?_, ?_⟩
  · intro w
    induction w with
    | nil => intro p hp; simp [OMA.S_mo_114805.properTerms] at hp
    | cons x xs ih =>
      intro p hp
      simp only [OMA.S_mo_114805.properTerms, List.mem_append, List.mem_map, List.mem_cons] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq | hq, rfl⟩
      · have := ih q hq
        simp only [List.length_cons]
        omega
      · subst hq
        simp
      · have := ih q hq
        simp only [List.length_cons]
        omega
  · intro u v i x y
    simp [OMA.S_mo_114805.wordProduct, List.prod_append, mul_assoc]
