import OMAStatements.S_mo_401389

namespace ZetaHerm
open OMA.S_mo_401389

lemma herm_rec (n : ℕ) (x : ℝ) :
    hermite (n + 2) x = 2 * x * hermite (n + 1) x - 2 * (n + 1 : ℕ) * hermite n x := rfl

lemma bnd_zero (x y : ℝ) : boundary 0 x y = 1 := by
  unfold boundary
  split_ifs with h
  · simp [hermite]
  · have : x - y ≠ 0 := sub_ne_zero.mpr h
    simp [hermite]
    field_simp

lemma bnd_step (n : ℕ) (x y : ℝ) :
    boundary (n + 1) x y =
      boundary n x y + hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * (n + 1).factorial) := by
  have hf : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
  by_cases hxy : x = y
  · subst hxy
    rcases n with _ | m
    · simp [boundary, hermite]
      ring
    · have hf1 : ((m + 1 + 1).factorial : ℝ) = (m + 2) * (m + 1).factorial := by
        push_cast [Nat.factorial_succ]; ring
      have hf2 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      simp only [boundary, if_true, Nat.add_one_sub_one]
      have hc : hermite (m + 2) x = 2 * x * hermite (m + 1) x - 2 * (m + 1 : ℕ) * hermite m x :=
        herm_rec m x
      have hd : hermite (m + 3) x = 2 * x * hermite (m + 2) x - 2 * (m + 2 : ℕ) * hermite (m + 1) x :=
        herm_rec (m + 1) x
      show _ = _
      rw [show m + 1 + 1 = m + 2 from rfl, show m + 2 + 1 = m + 3 from rfl]
      rw [hf1, pow_succ, pow_succ]
      push_cast at hc hd ⊢
      field_simp
      rw [hd, hc]
      ring
  · have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
    simp only [boundary, hxy, if_false]
    have hc : hermite (n + 2) x = 2 * x * hermite (n + 1) x - 2 * (n + 1 : ℕ) * hermite n x :=
      herm_rec n x
    have hc' : hermite (n + 2) y = 2 * y * hermite (n + 1) y - 2 * (n + 1 : ℕ) * hermite n y :=
      herm_rec n y
    rw [show n + 1 + 1 = n + 2 from rfl, hc, hc', hf, pow_succ, pow_succ]
    push_cast
    field_simp
    ring

lemma abel (N : ℕ) (x y t : ℝ) :
    (∑ n ∈ Finset.range (N + 1),
        t ^ n * hermite n x * hermite n y / (2 ^ n * n.factorial)) =
      t ^ N * boundary N x y +
        (1 - t) * ∑ n ∈ Finset.range N, t ^ n * boundary n x y := by
  induction N with
  | zero => simp [bnd_zero, hermite]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => t ^ n * boundary n x y) N,
      bnd_step]
    ring

end ZetaHerm

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := ZetaHerm.abel
