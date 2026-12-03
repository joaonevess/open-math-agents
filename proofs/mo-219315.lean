import OMAStatements.S_mo_219315

namespace Aux219315
open Polynomial

noncomputable def th (k j : ℕ) : ℝ := (2 * j + 1) * Real.pi / (2 * k)

lemma th_pos (k j : ℕ) (hk : 0 < k) : 0 < th k j := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  unfold th; positivity

lemma th_lt (k j : ℕ) (hk : 0 < k) (hj : j < k) : th k j < Real.pi := by
  unfold th
  have h1 : (j:ℝ) + 1 ≤ k := by exact_mod_cast hj
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

lemma one_add_cos_pos (k j : ℕ) (hk : 0 < k) (hj : j < k) : 0 < 1 + Real.cos (th k j) := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (th_pos k j hk).le le_rfl (th_lt k j hk hj)
  rw [Real.cos_pi] at this
  linarith

noncomputable def rr (k n j : ℕ) : ℝ := (1 + Real.cos (th k j)) ^ ((1:ℝ) / n)

lemma rr_pos (k n j : ℕ) (hk : 0 < k) (hj : j < k) : 0 < rr k n j :=
  Real.rpow_pos_of_pos (one_add_cos_pos k j hk hj) _

lemma rr_pow (k n j : ℕ) (hk : 0 < k) (hj : j < k) (hn : 0 < n) :
    (rr k n j) ^ n = 1 + Real.cos (th k j) := by
  unfold rr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_cos_pos k j hk hj).le]
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [one_div, inv_mul_cancel₀ this, Real.rpow_one]

lemma th_inj (k i j : ℕ) (hk : 0 < k) (h : th k i = th k j) : i = j := by
  unfold th at h
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hπ := Real.pi_pos
  field_simp at h
  have : (i:ℝ) = j := by nlinarith
  exact_mod_cast this

lemma rr_inj (k n i j : ℕ) (hk : 0 < k) (hn : 0 < n) (hi : i < k) (hj : j < k)
    (h : rr k n i = rr k n j) : i = j := by
  have h1 := rr_pow k n i hk hi hn
  have h2 := rr_pow k n j hk hj hn
  rw [h] at h1
  have h3 : Real.cos (th k i) = Real.cos (th k j) := by linarith
  apply th_inj k i j hk
  exact Real.injOn_cos ⟨(th_pos k i hk).le, (th_lt k i hk hi).le⟩
    ⟨(th_pos k j hk).le, (th_lt k j hk hj).le⟩ h3

lemma root (k n j : ℕ) (hk : 0 < k) (hn : 0 < n) (hj : j < k) (w : ℂ) (hw : w ^ n = 1) :
    ((Polynomial.Chebyshev.T ℂ (k : ℤ)).comp (X ^ n - 1)).eval (((rr k n j : ℝ) : ℂ) * w) = 0 := by
  rw [Polynomial.eval_comp]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  rw [mul_pow, hw, mul_one]
  have h1 : ((rr k n j : ℝ) : ℂ) ^ n - 1 = Complex.cos (th k j : ℂ) := by
    rw [← Complex.ofReal_pow, rr_pow k n j hk hj hn]
    push_cast
    ring
  rw [h1, Polynomial.Chebyshev.T_complex_cos]
  rw [Complex.cos_eq_zero_iff]
  refine ⟨j, ?_⟩
  unfold th
  have : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp



theorem final : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ w : ℂ, w ^ n = 1 →
    ∃ S : Finset ℂ, S.card = k ∧ ∀ z ∈ S,
      ((Polynomial.Chebyshev.T ℂ k).comp (Polynomial.X ^ n - 1)).eval z = 0 ∧
        ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * w := by
  intro k n hk hn w hw
  have hk' : 0 < k := hk
  have hn' : 0 < n := hn
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hn'.ne'] at hw
    exact zero_ne_one hw
  refine ⟨(Finset.range k).image (fun j => ((rr k n j : ℝ) : ℂ) * w), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have : ((rr k n i : ℝ) : ℂ) = ((rr k n j : ℝ) : ℂ) :=
      mul_right_cancel₀ hw0 h
    exact rr_inj k n i j hk' hn' hi hj (by exact_mod_cast this)
  · intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    rw [Finset.mem_range] at hj
    exact ⟨root k n j hk' hn' hj w hw, rr k n j, rr_pos k n j hk' hj, rfl⟩

end Aux219315

theorem OMA.solution : type_of% @OMA.S_mo_219315.main := by
  intro k n hk hn w hw
  exact Aux219315.final k n hk hn w hw
