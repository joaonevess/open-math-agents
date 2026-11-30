import OMAReductions.R_mo_188657_R1

namespace A8MO188657

open OMA.S_mo_188657

theorem h2 : OMA.R_mo_188657_R1.H2 := by
  intro X _ _ geo f hf hper
  obtain ⟨x⟩ := ‹Nonempty X›
  have hff : f (f x) = x := by simpa using congrFun hper x
  obtain ⟨γ, ⟨hγi, hγ0, hγ1⟩, uniq⟩ := geo x (f x)
  let r : Set.Icc (0:ℝ) (dist x (f x)) → Set.Icc (0:ℝ) (dist x (f x)) :=
    fun s => ⟨dist x (f x) - s, by constructor <;> linarith [s.2.1, s.2.2]⟩
  have hr : Isometry r := by
    apply Isometry.of_dist_eq
    intro s t
    simp only [Subtype.dist_eq, r, Real.dist_eq]
    rw [abs_sub_comm]
    congr 1
    ring
  have hδ : f ∘ γ ∘ r = γ := by
    apply uniq
    refine ⟨hf.comp (hγi.comp hr), ?_, ?_⟩
    · have e : r ⟨0, le_rfl, dist_nonneg⟩ = ⟨dist x (f x), dist_nonneg, le_rfl⟩ :=
        Subtype.ext (by simp [r])
      simp only [Function.comp_apply, e, hγ1, hff]
    · have e : r ⟨dist x (f x), dist_nonneg, le_rfl⟩ = ⟨0, le_rfl, dist_nonneg⟩ :=
        Subtype.ext (by simp [r])
      simp only [Function.comp_apply, e, hγ0]
  let m : Set.Icc (0:ℝ) (dist x (f x)) :=
    ⟨dist x (f x) / 2, by constructor <;> linarith [dist_nonneg (x := x) (y := f x)]⟩
  have hm : r m = m := Subtype.ext (by simp only [r, m]; ring)
  refine ⟨γ m, ?_⟩
  have := congrFun hδ m
  simpa only [Function.comp_apply, hm] using this

end A8MO188657

theorem OMA.solution : OMA.R_mo_188657_R1.H2 := A8MO188657.h2
