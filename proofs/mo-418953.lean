import OMAStatements.S_mo_418953

namespace ZetaAux
open OMA.S_mo_418953

def sigL : List ℕ := [6, 5, 8, 7, 28, 1, 0, 3, 2, 13, 16, 15, 18, 9, 34, 11, 10, 21, 12, 23, 40, 17, 42, 19, 44, 31, 52, 33, 4, 53, 26, 25, 36, 27, 14, 41, 32, 43, 58, 59, 20, 35, 22, 37, 24, 65, 66, 67, 68, 69, 56, 55, 76, 29, 78, 51, 50, 61, 38, 39, 30, 57, 82, 83, 88, 45, 46, 47, 48, 49, 90, 91, 92, 93, 98, 81, 102, 101, 54, 103, 60, 75, 62, 63, 64, 105, 110, 111, 112, 113, 70, 71, 72, 73, 74, 121, 120, 123, 124, 119, 106, 77, 108, 79, 84, 85, 100, 87, 104, 89, 80, 107, 86, 109, 94, 95, 122, 97, 114, 99, 96, 115, 116, 117, 118]
def invL : List ℕ := [6, 5, 8, 7, 28, 1, 0, 3, 2, 13, 16, 15, 18, 9, 34, 11, 10, 21, 12, 23, 40, 17, 42, 19, 44, 31, 30, 33, 4, 53, 60, 25, 36, 27, 14, 41, 32, 43, 58, 59, 20, 35, 22, 37, 24, 65, 66, 67, 68, 69, 56, 55, 26, 29, 78, 51, 50, 61, 38, 39, 80, 57, 82, 83, 84, 45, 46, 47, 48, 49, 90, 91, 92, 93, 94, 81, 52, 101, 54, 103, 110, 75, 62, 63, 104, 105, 112, 107, 64, 109, 70, 71, 72, 73, 114, 115, 120, 117, 74, 119, 106, 77, 76, 79, 108, 85, 100, 111, 102, 113, 86, 87, 88, 89, 118, 121, 122, 123, 124, 99, 96, 95, 116, 97, 98]

def enc (i : Cube 2) : ℕ := 25 * i.1.val + 5 * i.2.1.val + i.2.2.val

def dec (n : ℕ) : Cube 2 :=
  (⟨n / 25 % 5, by omega⟩, ⟨n / 5 % 5, by omega⟩, ⟨n % 5, by omega⟩)

def sg (i : Cube 2) : Cube 2 := dec (sigL.getD (enc i) 0)

theorem sg_dist : ∀ i : Cube 2, squaredDistance i (sg i) = 2 := by
  decide +kernel

theorem sg_inv : ∀ i : Cube 2, dec (invL.getD (enc (sg i)) 0) = i := by
  decide +kernel

theorem sg_inj : Function.Injective sg := by
  intro i j h
  have h1 := sg_inv i
  have h2 := sg_inv j
  rw [h] at h1
  rw [← h1, h2]

theorem sol : ∃ (r d : ℕ), 0 < r ∧ 0 < d ∧
    ∃ U : Matrix (Cube r) (Cube r) ℂ, U ∈ Matrix.unitaryGroup (Cube r) ℂ ∧
      ∀ i j, squaredDistance i j ≠ (d : ℤ) → U i j = 0 := by
  refine ⟨2, 2, by norm_num, by norm_num, Matrix.of fun i j => if sg i = j then (1 : ℂ) else 0, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i k
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (sg i)]
    · by_cases h : i = k
      · subst h; simp
      · have : sg k ≠ sg i := fun h' => h (sg_inj h').symm
        simp [h, this]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i j hij
    have : sg i ≠ j := by
      rintro rfl
      exact hij (by have := sg_dist i; simpa using this)
    simp [this]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_418953.main := ZetaAux.sol
