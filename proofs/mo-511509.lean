import OMAStatements.S_mo_511509
import Mathlib

namespace ZetaAux
open Finset OMA.S_mo_511509

lemma cs {n : ℕ} (d : Matrix (Fin n) (Fin n) ℝ) :
    (∑ ij : Fin n × Fin n, |d ij.1 ij.2|) ≤
      Real.sqrt (support d).card * Real.sqrt (∑ ij : Fin n × Fin n, (d ij.1 ij.2)^2) := by
  have hz : ∀ ij : Fin n × Fin n, ij ∉ support d → d ij.1 ij.2 = 0 := by
    intro ij hij
    by_contra h
    exact hij (by simp [support, h])
  have h1 : ∑ ij : Fin n × Fin n, |d ij.1 ij.2| = ∑ ij ∈ support d, |d ij.1 ij.2| := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro ij _ hij
    simp [hz ij hij]
  have h2 : ∑ ij : Fin n × Fin n, (d ij.1 ij.2)^2 = ∑ ij ∈ support d, (d ij.1 ij.2)^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro ij _ hij
    simp [hz ij hij]
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  rw [h1, h2]
  have := sq_sum_le_card_mul_sum_sq (s := support d) (f := fun ij : Fin n × Fin n => |d ij.1 ij.2|)
  simpa [sq_abs] using this

lemma supp {n : ℕ} (s t : Finset (Fin n)) :
    (support (Matrix.diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) -
      Matrix.diagonal (fun i => if i ∈ t then (1 : ℝ) else 0))).card ≤ s.card + t.card := by
  have hsub : support (Matrix.diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) -
      Matrix.diagonal (fun i => if i ∈ t then (1 : ℝ) else 0)) ⊆ (s ∪ t).image (fun i => (i, i)) := by
    rintro ⟨i, j⟩ h
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at h
    by_cases hij : i = j
    · subst hij
      simp only [Finset.mem_image, Finset.mem_union]
      refine ⟨i, ?_, rfl⟩
      by_contra hn
      rw [not_or] at hn
      apply h
      simp [hn.1, hn.2]
    · exfalso
      exact h (by simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij])
  calc _ ≤ ((s ∪ t).image (fun i => (i, i))).card := Finset.card_le_card hsub
    _ ≤ (s ∪ t).card := Finset.card_image_le
    _ ≤ s.card + t.card := Finset.card_union_le _ _

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_511509.main :=
  ⟨fun _ P Q => ZetaAux.cs (P - Q), fun _ s t => ZetaAux.supp s t⟩
