import OMAReductions.R_Erdos101_erdos_101_R40

open EuclideanGeometry

namespace A8E101R40

lemma lm_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = a i + r * (b i - a i) := by
  simp [AffineMap.lineMap_apply_module]
  ring

lemma pt_ext (X Y : ℝ²) (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma line_iff (a b U V : ℝ²) (hab : a ≠ b) (hUV : U ≠ V) (hU : U ∈ line[ℝ, a, b])
    (hV : V ∈ line[ℝ, a, b]) (n0 n1 c : ℝ) (hn : n0 ≠ 0 ∨ n1 ≠ 0)
    (hUc : n0 * U 0 + n1 * U 1 = c) (hVc : n0 * V 0 + n1 * V 1 = c) :
    ∀ X : ℝ², X ∈ line[ℝ, a, b] ↔ n0 * X 0 + n1 * X 1 = c := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hU hV
  obtain ⟨s, rfl⟩ := hU
  obtain ⟨s', rfl⟩ := hV
  have hss : s - s' ≠ 0 := by
    intro h
    apply hUV
    rw [sub_eq_zero.1 h]
  simp only [lm_coord] at hUc hVc
  have hnd : n0 * (b 0 - a 0) + n1 * (b 1 - a 1) = 0 := by
    have : (s - s') * (n0 * (b 0 - a 0) + n1 * (b 1 - a 1)) = 0 := by
      linear_combination hUc - hVc
    exact (mul_eq_zero.1 this).resolve_left hss
  have hna : n0 * a 0 + n1 * a 1 = c := by linear_combination hUc - s * hnd
  intro X
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [lm_coord]
    linear_combination hna + r * hnd
  · intro hX
    have hd : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hab
      apply pt_ext <;> linarith [h.1, h.2]
    have hw : n0 * (X 0 - a 0) + n1 * (X 1 - a 1) = 0 := by linear_combination hX - hna
    have hcross : (X 0 - a 0) * (b 1 - a 1) - (X 1 - a 1) * (b 0 - a 0) = 0 := by
      rcases hn with hn | hn
      · have : n0 * ((X 0 - a 0) * (b 1 - a 1) - (X 1 - a 1) * (b 0 - a 0)) = 0 := by
          linear_combination (b 1 - a 1) * hw - (X 1 - a 1) * hnd
        exact (mul_eq_zero.1 this).resolve_left hn
      · have : n1 * ((X 0 - a 0) * (b 1 - a 1) - (X 1 - a 1) * (b 0 - a 0)) = 0 := by
          linear_combination (X 0 - a 0) * hnd - (b 0 - a 0) * hw
        exact (mul_eq_zero.1 this).resolve_left hn
    rcases hd with hd | hd
    · refine ⟨(X 0 - a 0) / (b 0 - a 0), pt_ext _ _ ?_ ?_⟩
      · rw [lm_coord, div_mul_cancel₀ _ hd]
        ring
      · have : (X 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) = X 1 - a 1 := by
          rw [div_mul_eq_mul_div, div_eq_iff hd]
          linear_combination hcross
        rw [lm_coord, this]
        ring
    · refine ⟨(X 1 - a 1) / (b 1 - a 1), pt_ext _ _ ?_ ?_⟩
      · have : (X 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) = X 0 - a 0 := by
          rw [div_mul_eq_mul_div, div_eq_iff hd]
          linear_combination -hcross
        rw [lm_coord, this]
        ring
      · rw [lm_coord, div_mul_cancel₀ _ hd]
        ring

lemma line_of {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S) :
    ∃ a b : ℝ², a ≠ b ∧ L = line[ℝ, a, b] := by
  obtain ⟨⟨p, _, q, _, hpq, he⟩, _⟩ := h
  exact ⟨p, q, hpq, he.symm⟩

lemma choice_pts : ∀ L : AffineSubspace ℝ ℝ², ∃ a b : ℝ²,
    (∃ a' b' : ℝ², a' ≠ b' ∧ L = line[ℝ, a', b']) → a ≠ b ∧ L = line[ℝ, a, b] := by
  intro L
  by_cases h : ∃ a' b' : ℝ², a' ≠ b' ∧ L = line[ℝ, a', b']
  · obtain ⟨a, b, hab, hL⟩ := h
    exact ⟨a, b, fun _ => ⟨hab, hL⟩⟩
  · exact ⟨0, 0, fun h' => absurd h' h⟩

lemma props (B : Finset (AffineSubspace ℝ ℝ²)) (aL bL cL : AffineSubspace ℝ ℝ² → ℝ)
    (rep : ∀ L ∈ B, 0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0) :
    (∀ L₁ ∈ B, ∀ L₂ ∈ B,
        L₁ ≠ L₂ → aL L₁ * bL L₂ - aL L₂ * bL L₁ = 0 →
        ∀ p : ℝ², ¬ (p ∈ L₁ ∧ p ∈ L₂)) ∧
      (∀ L₁ ∈ B, ∀ L₂ ∈ B,
        aL L₁ * bL L₂ - aL L₂ * bL L₁ ≠ 0 →
        ∃ p : ℝ², p ∈ L₁ ∧ p ∈ L₂ ∧
          (∀ q : ℝ², q ∈ L₁ → q ∈ L₂ → q = p) ∧
          (aL L₁ * bL L₂ - aL L₂ * bL L₁) * p 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁ ∧
          (aL L₁ * bL L₂ - aL L₂ * bL L₁) * p 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁ ∧
          ∀ L₃ ∈ B,
            (p ∈ L₃ ↔
              aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
                bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
                cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) = 0)) := by
  constructor
  · intro L₁ h1 L₂ h2 hne hΔ p hp
    obtain ⟨hp1, hp2⟩ := hp
    apply hne
    obtain ⟨pos1, r1⟩ := rep L₁ h1
    obtain ⟨pos2, r2⟩ := rep L₂ h2
    have e1 := (r1 p).1 hp1
    have e2 := (r2 p).1 hp2
    have hn1 : aL L₁ ≠ 0 ∨ bL L₁ ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2] at pos1
      norm_num at pos1
    have hn2 : aL L₂ ≠ 0 ∨ bL L₂ ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2] at pos2
      norm_num at pos2
    apply SetLike.ext
    intro X
    rw [r1 X, r2 X]
    constructor
    · intro hX
      have hu : aL L₁ * (X 0 - p 0) + bL L₁ * (X 1 - p 1) = 0 := by linear_combination hX - e1
      have k1 : aL L₁ * (aL L₂ * (X 0 - p 0) + bL L₂ * (X 1 - p 1)) = 0 := by
        linear_combination (aL L₂) * hu + (X 1 - p 1) * hΔ
      have k2 : bL L₁ * (aL L₂ * (X 0 - p 0) + bL L₂ * (X 1 - p 1)) = 0 := by
        linear_combination (bL L₂) * hu - (X 0 - p 0) * hΔ
      have : aL L₂ * (X 0 - p 0) + bL L₂ * (X 1 - p 1) = 0 := by
        rcases hn1 with h | h
        · exact (mul_eq_zero.1 k1).resolve_left h
        · exact (mul_eq_zero.1 k2).resolve_left h
      linear_combination this + e2
    · intro hX
      have hu : aL L₂ * (X 0 - p 0) + bL L₂ * (X 1 - p 1) = 0 := by linear_combination hX - e2
      have k1 : aL L₂ * (aL L₁ * (X 0 - p 0) + bL L₁ * (X 1 - p 1)) = 0 := by
        linear_combination (aL L₁) * hu - (X 1 - p 1) * hΔ
      have k2 : bL L₂ * (aL L₁ * (X 0 - p 0) + bL L₁ * (X 1 - p 1)) = 0 := by
        linear_combination (bL L₁) * hu + (X 0 - p 0) * hΔ
      have : aL L₁ * (X 0 - p 0) + bL L₁ * (X 1 - p 1) = 0 := by
        rcases hn2 with h | h
        · exact (mul_eq_zero.1 k1).resolve_left h
        · exact (mul_eq_zero.1 k2).resolve_left h
      linear_combination this + e1
  · intro L₁ h1 L₂ h2 hΔ
    have r1 := (rep L₁ h1).2
    have r2 := (rep L₂ h2).2
    generalize aL L₁ = a1 at r1 hΔ ⊢
    generalize bL L₁ = b1 at r1 hΔ ⊢
    generalize cL L₁ = c1 at r1 ⊢
    generalize aL L₂ = a2 at r2 hΔ ⊢
    generalize bL L₂ = b2 at r2 hΔ ⊢
    generalize cL L₂ = c2 at r2 ⊢
    have hx : (a1 * b2 - a2 * b1) * ((b1 * c2 - b2 * c1) / (a1 * b2 - a2 * b1)) =
        b1 * c2 - b2 * c1 := mul_div_cancel₀ _ hΔ
    have hy : (a1 * b2 - a2 * b1) * ((c1 * a2 - c2 * a1) / (a1 * b2 - a2 * b1)) =
        c1 * a2 - c2 * a1 := mul_div_cancel₀ _ hΔ
    set x := (b1 * c2 - b2 * c1) / (a1 * b2 - a2 * b1) with hxdef
    set y := (c1 * a2 - c2 * a1) / (a1 * b2 - a2 * b1) with hydef
    have hR0 : (!₂[x, y] : ℝ²) 0 = x := by simp
    have hR1 : (!₂[x, y] : ℝ²) 1 = y := by simp
    have on1 : a1 * x + b1 * y + c1 = 0 := by
      have : (a1 * b2 - a2 * b1) * (a1 * x + b1 * y + c1) = 0 := by
        linear_combination a1 * hx + b1 * hy
      exact (mul_eq_zero.1 this).resolve_left hΔ
    have on2 : a2 * x + b2 * y + c2 = 0 := by
      have : (a1 * b2 - a2 * b1) * (a2 * x + b2 * y + c2) = 0 := by
        linear_combination a2 * hx + b2 * hy
      exact (mul_eq_zero.1 this).resolve_left hΔ
    refine ⟨!₂[x, y], (r1 _).2 (by rw [hR0, hR1]; exact on1),
      (r2 _).2 (by rw [hR0, hR1]; exact on2), ?_, by rw [hR0]; exact hx,
      by rw [hR1]; exact hy, ?_⟩
    · intro q hq1 hq2
      have e1 := (r1 q).1 hq1
      have e2 := (r2 q).1 hq2
      apply pt_ext
      · rw [hR0]
        have : (a1 * b2 - a2 * b1) * (q 0 - x) = 0 := by
          linear_combination b2 * e1 - b1 * e2 - hx
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hΔ)
      · rw [hR1]
        have : (a1 * b2 - a2 * b1) * (q 1 - y) = 0 := by
          linear_combination a1 * e2 - a2 * e1 - hy
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hΔ)
    · intro L₃ h3
      rw [(rep L₃ h3).2, hR0, hR1]
      generalize aL L₃ = a3
      generalize bL L₃ = b3
      generalize cL L₃ = c3
      have key : a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2) =
          (a1 * b2 - a2 * b1) * (a3 * x + b3 * y + c3) := by
        linear_combination (-a3) * hx - b3 * hy
      rw [key]
      constructor
      · intro h
        rw [h, mul_zero]
      · intro h
        exact (mul_eq_zero.1 h).resolve_left hΔ

end A8E101R40

open A8E101R40 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R40.H1 := by
  intro S B hB
  choose pa pb hp using choice_pts
  have rep : ∀ L ∈ B, 0 < (pb L 1 - pa L 1) ^ 2 + (pa L 0 - pb L 0) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ (pb L 1 - pa L 1) * p 0 + (pa L 0 - pb L 0) * p 1 +
        (-((pb L 1 - pa L 1) * pa L 0 + (pa L 0 - pb L 0) * pa L 1)) = 0 := by
    intro L hL
    obtain ⟨hne, hLeq⟩ := hp L (line_of (hB L hL))
    have hn : pb L 1 - pa L 1 ≠ 0 ∨ pa L 0 - pb L 0 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply pt_ext <;> linarith [h.1, h.2]
    constructor
    · rcases hn with h | h
      · have := mul_self_pos.2 h
        nlinarith [sq_nonneg (pa L 0 - pb L 0)]
      · have := mul_self_pos.2 h
        nlinarith [sq_nonneg (pb L 1 - pa L 1)]
    · intro X
      have hmem : (X ∈ L) = (X ∈ line[ℝ, pa L, pb L]) :=
        congrArg (fun M : AffineSubspace ℝ ℝ² => X ∈ M) hLeq
      rw [hmem]
      have hli := line_iff (pa L) (pb L) (pa L) (pb L) hne hne
        (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
        (pb L 1 - pa L 1) (pa L 0 - pb L 0)
        ((pb L 1 - pa L 1) * pa L 0 + (pa L 0 - pb L 0) * pa L 1) hn rfl (by ring) X
      rw [hli]
      constructor <;> intro h <;> linarith
  obtain ⟨aL, bL, cL, rep'⟩ : ∃ aL bL cL : AffineSubspace ℝ ℝ² → ℝ, ∀ L ∈ B,
      0 < (aL L) ^ 2 + (bL L) ^ 2 ∧ ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0 :=
    ⟨fun L => pb L 1 - pa L 1, fun L => pa L 0 - pb L 0,
      fun L => -((pb L 1 - pa L 1) * pa L 0 + (pa L 0 - pb L 0) * pa L 1), rep⟩
  exact ⟨aL, bL, cL, rep', props B aL bL cL rep'⟩
