import OMAStatements.S_arxiv_2309_00799

namespace ZetaAux2309

lemma ratio_aux (w x y x' y' : ℂ) (s1 : x' - x = x * y' + x' * y)
    (s2 : y' - y = 2 * x * x' - w * (x + x')) (hd : 1 - y + w * x - 2 * x ^ 2 ≠ 0) :
    (y' + x' - w) * (y' - x' + w) * ((y - w * x + 1) * (y + w * x - 1)) =
      (y + x - w) * (y - x + w) * ((y' - w * x' + 1) * (y' + w * x' - 1)) := by
  set d : ℂ := 1 - y + w * x - 2 * x ^ 2 with hd'
  have hu : x' * d = x * (1 + y - w * x) := by
    rw [hd']; linear_combination s1 + x * s2
  have hv : y' * d = (y - w * x) * d + (2 * x - w) * (x * (1 + y - w * x)) := by
    linear_combination d * s2 + (2 * x - w) * hu
  have key : d ^ 2 * ((y' + x' - w) * (y' - x' + w) * ((y - w * x + 1) * (y + w * x - 1)) -
      (y + x - w) * (y - x + w) * ((y' - w * x' + 1) * (y' + w * x' - 1))) = 0 := by
    have h1 : d ^ 2 * ((y' + x' - w) * (y' - x' + w) * ((y - w * x + 1) * (y + w * x - 1)) -
        (y + x - w) * (y - x + w) * ((y' - w * x' + 1) * (y' + w * x' - 1))) =
        (y' * d + x' * d - w * d) * (y' * d - x' * d + w * d) *
          ((y - w * x + 1) * (y + w * x - 1)) -
        (y + x - w) * (y - x + w) *
          ((y' * d - w * (x' * d) + d) * (y' * d + w * (x' * d) - d)) := by ring
    rw [h1, hv, hu, hd']; ring
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have := (mul_eq_zero.mp key).resolve_left hd2
  exact sub_eq_zero.mp this

end ZetaAux2309

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_00799.main := by
  intro w hw
  have hw1 : w - 1 ≠ 0 := by
    intro h; apply hw; have : w = 1 := by linear_combination h
    rw [this]; norm_num
  have hw2 : w + 1 ≠ 0 := by
    intro h; apply hw; have : w = -1 := by linear_combination h
    rw [this]; norm_num
  have hw3 : 1 - w ≠ 0 := by
    intro h; apply hw1; linear_combination -h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨h1, h2⟩
        simp only [OMA.S_arxiv_2309_00799.line41, OMA.S_arxiv_2309_00799.line12] at h1 h2
        have h3 : (w - 1) * (x + 1) = 0 := by linear_combination h1 - h2
        have hx : x = -1 := by
          have := (mul_eq_zero.mp h3).resolve_left hw1
          linear_combination this
        subst hx
        have hy : y = 1 + w := by linear_combination h2
        rw [hy]
      · intro h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hx, hy⟩ := h
        subst hx hy
        simp only [OMA.S_arxiv_2309_00799.line41, OMA.S_arxiv_2309_00799.line12]
        constructor <;> ring
    · constructor
      · rintro ⟨h1, h2⟩
        simp only [OMA.S_arxiv_2309_00799.line23, OMA.S_arxiv_2309_00799.line12] at h1 h2
        have h3 : (w + 1) * (x - 1) = 0 := by linear_combination h1 - h2
        have hx : x = 1 := by
          have := (mul_eq_zero.mp h3).resolve_left hw2
          linear_combination this
        subst hx
        have hy : y = w - 1 := by linear_combination h1
        rw [hy]
      · intro h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hx, hy⟩ := h
        subst hx hy
        simp only [OMA.S_arxiv_2309_00799.line23, OMA.S_arxiv_2309_00799.line12]
        constructor <;> ring
    · constructor
      · rintro ⟨h1, h2⟩
        simp only [OMA.S_arxiv_2309_00799.line23, OMA.S_arxiv_2309_00799.line34] at h1 h2
        have h3 : (1 - w) * (x + 1) = 0 := by linear_combination h1 - h2
        have hx : x = -1 := by
          have := (mul_eq_zero.mp h3).resolve_left hw3
          linear_combination this
        subst hx
        have hy : y = -w - 1 := by linear_combination h2
        rw [hy]
      · intro h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hx, hy⟩ := h
        subst hx hy
        simp only [OMA.S_arxiv_2309_00799.line23, OMA.S_arxiv_2309_00799.line34]
        constructor <;> ring
    · constructor
      · rintro ⟨h1, h2⟩
        simp only [OMA.S_arxiv_2309_00799.line34, OMA.S_arxiv_2309_00799.line41] at h1 h2
        have h3 : (w + 1) * (x - 1) = 0 := by linear_combination h2 - h1
        have hx : x = 1 := by
          have := (mul_eq_zero.mp h3).resolve_left hw2
          linear_combination this
        subst hx
        have hy : y = 1 - w := by linear_combination h1
        rw [hy]
      · intro h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hx, hy⟩ := h
        subst hx hy
        simp only [OMA.S_arxiv_2309_00799.line34, OMA.S_arxiv_2309_00799.line41]
        constructor <;> ring
  · simp only [OMA.S_arxiv_2309_00799.Indeterminate, OMA.S_arxiv_2309_00799.forwardDen,
      OMA.S_arxiv_2309_00799.forwardNumZ, OMA.S_arxiv_2309_00799.forwardNumU]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring
  · rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨s1, s2⟩ hd hp hq
    simp only [OMA.S_arxiv_2309_00799.forwardDen] at hd
    simp only [OMA.S_arxiv_2309_00799.lineRatio]
    rw [div_eq_div_iff hq hp]
    simp only [OMA.S_arxiv_2309_00799.lineDen, OMA.S_arxiv_2309_00799.line12,
      OMA.S_arxiv_2309_00799.line23, OMA.S_arxiv_2309_00799.line34,
      OMA.S_arxiv_2309_00799.line41]
    have := ZetaAux2309.ratio_aux w x y x' y' s1 s2 hd
    linear_combination this
  · refine ⟨(0, 0), (0, 2), ?_, ?_, ?_⟩
    · simp [OMA.S_arxiv_2309_00799.lineDen, OMA.S_arxiv_2309_00799.line23,
        OMA.S_arxiv_2309_00799.line41]
    · simp only [OMA.S_arxiv_2309_00799.lineDen, OMA.S_arxiv_2309_00799.line23,
        OMA.S_arxiv_2309_00799.line41]
      norm_num
    · simp only [OMA.S_arxiv_2309_00799.lineRatio, OMA.S_arxiv_2309_00799.lineDen,
        OMA.S_arxiv_2309_00799.line12, OMA.S_arxiv_2309_00799.line23,
        OMA.S_arxiv_2309_00799.line34, OMA.S_arxiv_2309_00799.line41]
      intro h
      apply hw
      norm_num at h
      field_simp at h
      linear_combination (1 / 4 : ℂ) * h
