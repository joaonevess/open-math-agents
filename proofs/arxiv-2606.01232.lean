import OMAStatements.S_arxiv_2606_01232

namespace ZetaAux
open OMA.S_arxiv_2606_01232

theorem exists_ne {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) : ∃ j, r j ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hr
  exact ⟨j, hj⟩

theorem S2_pos {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) : 0 < ∑ j, r j ^ 2 := by
  obtain ⟨j, hj⟩ := exists_ne r hr
  have h1 : 0 < r j ^ 2 := by positivity
  calc 0 < r j ^ 2 := h1
    _ ≤ ∑ j, r j ^ 2 :=
      Finset.single_le_sum (f := fun j => r j ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)

theorem n_pos {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) : (0 : ℝ) < n := by
  obtain ⟨j, _⟩ := exists_ne r hr
  exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; exact j.elim0)

theorem sq_identity {n : ℕ} (a : Fin n → ℝ) :
    ∑ i, ∑ j, (a i - a j) ^ 2 = 2 * (n * ∑ i, a i ^ 2 - (∑ i, a i) ^ 2) := by
  have h : ∀ i j, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := fun i j => by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem part_i {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) :
    1 ≤ ipr r ∧ (ipr r = 1 ↔ ∀ i j, |r i| = |r j|) := by
  have hS := S2_pos r hr
  have hid := sq_identity (fun j => r j ^ 2)
  have h4 : ∀ j, (r j ^ 2) ^ 2 = r j ^ 4 := fun j => by ring
  simp only [h4] at hid
  have hnn : 0 ≤ ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hden : 0 < (∑ j, r j ^ 2) ^ 2 := by positivity
  unfold ipr
  constructor
  · rw [le_div_iff₀ hden]; nlinarith [hid, hnn]
  · rw [div_eq_one_iff_eq hden.ne']
    constructor
    · intro h
      have h0 : ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 = 0 := by rw [hid]; linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)] at h0
      intro i j
      have h1 := h0 i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at h1
      have h2 := h1 j (Finset.mem_univ j)
      have h3 : r i ^ 2 = r j ^ 2 := by nlinarith [h2, sq_nonneg (r i ^ 2 - r j ^ 2)]
      exact sq_eq_sq_iff_abs_eq_abs _ _ |>.mp h3
    · intro h
      have h1 : ∀ i j, (r i ^ 2 - r j ^ 2) ^ 2 = 0 := fun i j => by
        have := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (h i j)
        rw [this]; ring
      have h0 : ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 = 0 := by simp [h1]
      rw [hid] at h0; linarith

theorem part_ii {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) :
    ipr r ≤ n ∧ (ipr r = n ↔ ∃! j, r j ≠ 0) := by
  have hS := S2_pos r hr
  have hn := n_pos r hr
  have hden : 0 < (∑ j, r j ^ 2) ^ 2 := by positivity
  have hkey : (∑ j, r j ^ 2) ^ 2 - ∑ j, r j ^ 4 =
      ∑ i, r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have : ∀ i, r i ^ 2 * r i ^ 2 = r i ^ 4 := fun i => by ring
    simp only [this]
    ring
  have hle : ∀ i, r i ^ 2 ≤ ∑ j, r j ^ 2 := fun i =>
    Finset.single_le_sum (f := fun j => r j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) :=
    fun i _ => mul_nonneg (sq_nonneg _) (by linarith [hle i])
  have hnn : 0 ≤ ∑ i, r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) := Finset.sum_nonneg hterm
  unfold ipr
  constructor
  · rw [div_le_iff₀ hden]; nlinarith [hkey, hnn]
  · rw [div_eq_iff hden.ne']
    constructor
    · intro h
      have hS4 : ∑ j, r j ^ 4 = (∑ j, r j ^ 2) ^ 2 :=
        mul_left_cancel₀ hn.ne' h
      have h0 : ∑ i, r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) = 0 := by rw [← hkey]; linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg hterm] at h0
      have hdich : ∀ i, r i ≠ 0 → r i ^ 2 = ∑ j, r j ^ 2 := by
        intro i hi
        have h1 := h0 i (Finset.mem_univ i)
        have h2 : r i ^ 2 ≠ 0 := by positivity
        have := (mul_eq_zero.mp h1).resolve_left h2
        linarith
      obtain ⟨j0, hj0⟩ := exists_ne r hr
      refine ⟨j0, hj0, fun j1 hj1 => ?_⟩
      by_contra hne
      have e0 := hdich j0 hj0
      have e1 := hdich j1 hj1
      have h5 : r j0 ^ 2 + r j1 ^ 2 ≤ ∑ j, r j ^ 2 := by
        rw [← Finset.sum_pair (f := fun j => r j ^ 2) (Ne.symm hne)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => sq_nonneg _)
      linarith
    · rintro ⟨j0, hj0, huniq⟩
      have hz : ∀ j, j ≠ j0 → r j = 0 := fun j hj => by
        by_contra h; exact hj (huniq j h)
      have e2 : ∑ j, r j ^ 2 = r j0 ^ 2 :=
        Finset.sum_eq_single j0 (fun j _ hj => by simp [hz j hj]) (by simp)
      have e4 : ∑ j, r j ^ 4 = r j0 ^ 4 :=
        Finset.sum_eq_single j0 (fun j _ hj => by simp [hz j hj]) (by simp)
      rw [e2, e4]; ring

theorem part_iii {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) (c : ℝ) (hc : c ≠ 0) :
    ipr (c • r) = ipr r := by
  have hS := S2_pos r hr
  unfold ipr
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  field_simp

theorem part_iv {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) (d : Fin n → ℝ) (D : ℝ)
    (hd : ∀ j, 0 < d j) (hD : ∀ j, d j ≤ D) :
    ipr r * (∑ j, r j ^ 2) / (n * D) ≤ (∑ j, r j ^ 4 / d j) / (∑ j, r j ^ 2) := by
  have hS := S2_pos r hr
  have hn := n_pos r hr
  obtain ⟨j0, _⟩ := exists_ne r hr
  have hDpos : 0 < D := lt_of_lt_of_le (hd j0) (hD j0)
  have e : ipr r * (∑ j, r j ^ 2) / (n * D) = (∑ j, r j ^ 4) / D / ∑ j, r j ^ 2 := by
    unfold ipr
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ hS.le
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (by positivity) (hd j) (hD j)

end ZetaAux

open OMA.S_arxiv_2606_01232 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_01232.main := by
  intro n r hr
  exact ⟨ZetaAux.part_i r hr, ZetaAux.part_ii r hr, fun c hc => ZetaAux.part_iii r hr c hc,
    fun d D hd hD => ZetaAux.part_iv r hr d D hd hD⟩
