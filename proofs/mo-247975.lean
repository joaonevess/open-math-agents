import OMAStatements.S_mo_247975

namespace ZetaAux
open Set

theorem ivt01 (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (z : ℝ) (hz : z ∈ uIcc (f u) (f v)) : ∃ w ∈ Icc (0:ℝ) 1, f w = z := by
  have := intermediate_value_uIcc (hf.mono (uIcc_subset_Icc hu hv)) hz
  obtain ⟨w, hw, hfw⟩ := this
  exact ⟨w, uIcc_subset_Icc hu hv hw, hfw⟩

theorem core (h₁ h₂ : ℝ → ℝ) (c1 : ContinuousOn h₁ (Icc 0 1)) (c2 : ContinuousOn h₂ (Icc 0 1))
    (eq : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ x' ∈ Icc (0:ℝ) 1, ∀ y' ∈ Icc (0:ℝ) 1,
      h₁ x + h₂ y = h₁ x' + h₂ y' → x * y = x' * y')
    (y0 w : ℝ) (hw : (y0 = 0 ∧ w = 1) ∨ (y0 = 1 ∧ w = 0))
    (hpos : 0 < (h₁ 1 - h₁ 0) * (h₂ y0 - h₂ w)) : False := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hy0 : y0 ∈ Icc (0:ℝ) 1 := by rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hww : w ∈ Icc (0:ℝ) 1 := by rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  obtain ⟨a, ha⟩ : ∃ a, a = h₁ 1 - h₁ 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = h₂ y0 - h₂ w := ⟨_, rfl⟩
  rw [← ha, ← hb] at hpos
  have hT : ∃ t : ℝ, (0 < t ∧ t < a ∧ t < b) ∨ (a < t ∧ t < 0 ∧ b < t) := by
    rcases lt_or_gt_of_ne hpos.ne' with h | h
    · -- a * b < 0 impossible
      exact absurd hpos (by linarith)
    · rcases lt_or_gt_of_ne (show a ≠ 0 by rintro rfl; simp at hpos) with h' | h'
      · have hb' : b < 0 := by
          by_contra hcon
          push Not at hcon
          nlinarith
        refine ⟨max a b / 2, Or.inr ⟨?_, ?_, ?_⟩⟩
        · have := max_lt h' hb'
          have := le_max_left a b
          linarith
        · have := max_lt h' hb'
          linarith
        · have := max_lt h' hb'
          have := le_max_right a b
          linarith
      · have hb' : 0 < b := by
          by_contra hcon
          push Not at hcon
          nlinarith
        refine ⟨min a b / 2, Or.inl ⟨?_, ?_, ?_⟩⟩
        · have := lt_min h' hb'
          linarith
        · have := lt_min h' hb'
          have := min_le_left a b
          linarith
        · have := lt_min h' hb'
          have := min_le_right a b
          linarith
  obtain ⟨t, ht⟩ := hT
  have ht0 : t ≠ 0 := by rcases ht with ⟨h, _⟩ | ⟨_, h, _⟩ <;> [exact h.ne'; exact h.ne]
  have htb : t ≠ b := by
    rcases ht with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> [exact h.ne; exact h.ne']
  have hmemA : h₁ 0 + t ∈ uIcc (h₁ 0) (h₁ 1) := by
    rw [Set.mem_uIcc]
    rcases ht with ⟨h, h', _⟩ | ⟨h, h', _⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hmemB : h₂ y0 - t ∈ uIcc (h₂ y0) (h₂ w) := by
    rw [Set.mem_uIcc]
    rcases ht with ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨x, hx, hxe⟩ := ivt01 h₁ c1 0 1 h0 h1 _ hmemA
  obtain ⟨y, hy, hye⟩ := ivt01 h₂ c2 y0 w hy0 hww _ hmemB
  have hxpos : 0 < x := by
    rcases hx.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply ht0; rw [← h] at hxe; linarith
  have hypos : 0 < y := by
    rcases hy.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hye
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · apply ht0; linarith
      · apply htb; linarith
  have h5 := eq x hx y hy 0 h0 y0 hy0 (by linarith)
  have h6 : 0 < x * y := mul_pos hxpos hypos
  rw [zero_mul] at h5
  linarith

theorem sol :
    ¬ ∃ (Φ h₁ h₂ : ℝ → ℝ), ContinuousOn h₁ (Icc 0 1) ∧ ContinuousOn h₂ (Icc 0 1) ∧
      ContinuousOn Φ (image2 (fun x y => h₁ x + h₂ y) (Icc 0 1) (Icc 0 1)) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x * y = Φ (h₁ x + h₂ y) := by
  rintro ⟨Φ, h₁, h₂, c1, c2, -, h⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have eq : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ x' ∈ Icc (0:ℝ) 1, ∀ y' ∈ Icc (0:ℝ) 1,
      h₁ x + h₂ y = h₁ x' + h₂ y' → x * y = x' * y' := by
    intro x hx y hy x' hx' y' hy' he
    rw [h x hx y hy, h x' hx' y' hy', he]
  have hc1 : h₁ 1 - h₁ 0 ≠ 0 := by
    intro hh
    have := eq 1 h1 1 h1 0 h0 1 h1 (by linarith)
    norm_num at this
  have hc2 : h₂ 1 - h₂ 0 ≠ 0 := by
    intro hh
    have := eq 1 h1 1 h1 1 h1 0 h0 (by linarith)
    norm_num at this
  rcases lt_or_gt_of_ne (mul_ne_zero hc1 hc2) with hneg | hpos
  · exact core h₁ h₂ c1 c2 eq 0 1 (Or.inl ⟨rfl, rfl⟩) (by nlinarith [hneg])
  · exact core h₁ h₂ c1 c2 eq 1 0 (Or.inr ⟨rfl, rfl⟩) (by simpa using hpos)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_247975.main := ZetaAux.sol
