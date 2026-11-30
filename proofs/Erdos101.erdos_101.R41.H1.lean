import OMAReductions.R_Erdos101_erdos_101_R41

open EuclideanGeometry

namespace A8E101R41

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

lemma sq_sum_pos (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + y ^ 2 := by
  rcases h with h | h
  · have := mul_self_pos.2 h
    nlinarith [sq_nonneg y]
  · have := mul_self_pos.2 h
    nlinarith [sq_nonneg x]

lemma roots_finite (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Set.Finite {t : ℝ | a * t + b * t ^ 2 + c = 0} := by
  rcases eq_or_ne b 0 with hb | hb
  · have ha : a ≠ 0 := h.resolve_right (fun h' => h' hb)
    apply (Set.finite_singleton (-c / a)).subset
    intro t ht
    simp only [Set.mem_setOf_eq, hb, zero_mul, add_zero] at ht
    rw [Set.mem_singleton_iff, eq_div_iff ha]
    linarith
  · by_cases hex : ∃ t1, a * t1 + b * t1 ^ 2 + c = 0
    · obtain ⟨t1, ht1⟩ := hex
      apply (Set.toFinite ({t1, -a / b - t1} : Set ℝ)).subset
      intro t ht
      simp only [Set.mem_setOf_eq] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases h1 : t = t1
      · left
        exact h1
      · right
        have hfac : (t - t1) * (a + b * (t + t1)) = 0 := by linear_combination ht - ht1
        have h2 := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 h1)
        rw [eq_sub_iff_add_eq, eq_div_iff hb]
        linarith
    · apply Set.finite_empty.subset
      intro t ht
      exact hex ⟨t, ht⟩

lemma inv_inj (X Y Z W : ℝ) (hr : 0 < X ^ 2 + Y ^ 2) (hs : 0 < Z ^ 2 + W ^ 2)
    (h0 : X / (X ^ 2 + Y ^ 2) = Z / (Z ^ 2 + W ^ 2))
    (h1 : Y / (X ^ 2 + Y ^ 2) = W / (Z ^ 2 + W ^ 2)) : X = Z ∧ Y = W := by
  have e0 := (div_eq_div_iff hr.ne' hs.ne').1 h0
  have e1 := (div_eq_div_iff hr.ne' hs.ne').1 h1
  have hrs : (X ^ 2 + Y ^ 2) * (Z ^ 2 + W ^ 2) * ((Z ^ 2 + W ^ 2) - (X ^ 2 + Y ^ 2)) = 0 := by
    linear_combination (X * (Z ^ 2 + W ^ 2) + Z * (X ^ 2 + Y ^ 2)) * e0 +
      (Y * (Z ^ 2 + W ^ 2) + W * (X ^ 2 + Y ^ 2)) * e1
  have hsr : Z ^ 2 + W ^ 2 = X ^ 2 + Y ^ 2 := by
    have := (mul_eq_zero.1 hrs).resolve_left (mul_pos hr hs).ne'
    linarith
  rw [hsr] at e0 e1
  exact ⟨mul_right_cancel₀ hr.ne' e0, mul_right_cancel₀ hr.ne' e1⟩

lemma circle_iff (u v X Y : ℝ) (hr : 0 < X ^ 2 + Y ^ 2) :
    u * X + v * Y = 1 ↔
      (X / (X ^ 2 + Y ^ 2) - u / 2) ^ 2 + (Y / (X ^ 2 + Y ^ 2) - v / 2) ^ 2 =
        (u ^ 2 + v ^ 2) / 4 := by
  have hr0 := hr.ne'
  have key : (X / (X ^ 2 + Y ^ 2) - u / 2) ^ 2 + (Y / (X ^ 2 + Y ^ 2) - v / 2) ^ 2 -
      (u ^ 2 + v ^ 2) / 4 = (1 - (u * X + v * Y)) / (X ^ 2 + Y ^ 2) := by
    field_simp
    ring
  constructor
  · intro h
    rw [← sub_eq_zero, key, h, sub_self, zero_div]
  · intro h
    rw [← sub_eq_zero, key, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · exact absurd h hr0

end A8E101R41

open A8E101R41 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R41.H1 := by
  intro S B hB
  choose pa pb hp using choice_pts
  have rep0 : ∀ L ∈ B, (pb L 1 - pa L 1 ≠ 0 ∨ pa L 0 - pb L 0 ≠ 0) ∧
      ∀ p : ℝ², p ∈ L ↔ (pb L 1 - pa L 1) * p 0 + (pa L 0 - pb L 0) * p 1 +
        (-((pb L 1 - pa L 1) * pa L 0 + (pa L 0 - pb L 0) * pa L 1)) = 0 := by
    intro L hL
    obtain ⟨hne, hLeq⟩ := hp L (line_of (hB L hL))
    have hn : pb L 1 - pa L 1 ≠ 0 ∨ pa L 0 - pb L 0 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply pt_ext <;> linarith [h.1, h.2]
    refine ⟨hn, fun X => ?_⟩
    have hmem : (X ∈ L) = (X ∈ line[ℝ, pa L, pb L]) :=
      congrArg (fun M : AffineSubspace ℝ ℝ² => X ∈ M) hLeq
    rw [hmem]
    have hli := line_iff (pa L) (pb L) (pa L) (pb L) hne hne
      (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
      (pb L 1 - pa L 1) (pa L 0 - pb L 0)
      ((pb L 1 - pa L 1) * pa L 0 + (pa L 0 - pb L 0) * pa L 1) hn rfl (by ring) X
    rw [hli]
    constructor <;> intro h <;> linarith
  obtain ⟨aL, bL, cL, rep⟩ : ∃ aL bL cL : AffineSubspace ℝ ℝ² → ℝ, ∀ L ∈ B,
      (aL L ≠ 0 ∨ bL L ≠ 0) ∧ ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0 :=
    ⟨fun L => pb L 1 - pa L 1, fun L => pa L 0 - pb L 0,
      fun L => -((pb L 1 - pa L 1) * pa L 0 + (pa L 0 - pb L 0) * pa L 1), rep0⟩
  have hfin : ((⋃ L ∈ (B : Set (AffineSubspace ℝ ℝ²)),
      {t : ℝ | aL L * t + bL L * t ^ 2 + cL L = 0}) ∪
      ((fun p : ℝ² => p 0) '' (S : Set ℝ²))).Finite :=
    (B.finite_toSet.biUnion fun L hL => roots_finite _ _ _ (rep L hL).1).union
      (S.finite_toSet.image _)
  obtain ⟨t, -, ht⟩ := Set.infinite_univ.exists_notMem_finite hfin
  have htL : ∀ L ∈ B, aL L * t + bL L * t ^ 2 + cL L ≠ 0 := fun L hL h0 =>
    ht (Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hL) h0))
  have htS : ∀ p ∈ S, p 0 ≠ t := fun p hp h0 => ht (Or.inr ⟨p, hp, h0⟩)
  obtain ⟨o, ho0, ho1⟩ : ∃ o : ℝ², o 0 = t ∧ o 1 = t ^ 2 := ⟨!₂[t, t ^ 2], by simp, by simp⟩
  have hc : ∀ L ∈ B, aL L * o 0 + bL L * o 1 + cL L ≠ 0 := by
    intro L hL
    rw [ho0, ho1]
    exact htL L hL
  obtain ⟨uL, vL, huv⟩ : ∃ uL vL : AffineSubspace ℝ ℝ² → ℝ, ∀ L ∈ B,
      uL L * (aL L * o 0 + bL L * o 1 + cL L) = -aL L ∧
        vL L * (aL L * o 0 + bL L * o 1 + cL L) = -bL L :=
    ⟨fun L => -aL L / (aL L * o 0 + bL L * o 1 + cL L),
      fun L => -bL L / (aL L * o 0 + bL L * o 1 + cL L),
      fun L hL => ⟨div_mul_cancel₀ _ (hc L hL), div_mul_cancel₀ _ (hc L hL)⟩⟩
  have rep' : ∀ L ∈ B, (uL L ≠ 0 ∨ vL L ≠ 0) ∧
      ∀ p : ℝ², p ∈ L ↔ uL L * (p 0 - o 0) + vL L * (p 1 - o 1) = 1 := by
    intro L hL
    obtain ⟨hu, hv⟩ := huv L hL
    obtain ⟨hab, hrep⟩ := rep L hL
    have hcL := hc L hL
    constructor
    · rcases hab with ha | hb
      · left
        intro h0
        rw [h0, zero_mul] at hu
        exact ha (by linarith)
      · right
        intro h0
        rw [h0, zero_mul] at hv
        exact hb (by linarith)
    · intro p
      rw [hrep p]
      constructor
      · intro h
        have h3 : (uL L * (p 0 - o 0) + vL L * (p 1 - o 1) - 1) *
            (aL L * o 0 + bL L * o 1 + cL L) = 0 := by
          linear_combination (p 0 - o 0) * hu + (p 1 - o 1) * hv - h
        have h2 := (mul_eq_zero.1 h3).resolve_right hcL
        linarith
      · intro h
        linear_combination (p 0 - o 0) * hu + (p 1 - o 1) * hv -
          (aL L * o 0 + bL L * o 1 + cL L) * h
  have hpos : ∀ p ∈ S, 0 < (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 := by
    intro p hp
    have h0 : p 0 - o 0 ≠ 0 := by
      rw [ho0]
      exact sub_ne_zero.2 (htS p hp)
    exact sq_sum_pos _ _ (Or.inl h0)
  refine ⟨o, uL, vL, hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL hoL
    exact hc L hL (((rep L hL).2 o).1 hoL)
  · intro L hL
    exact ⟨sq_sum_pos _ _ (rep' L hL).1, (rep' L hL).2⟩
  · intro L₁ h1 L₂ h2 hu hv
    apply SetLike.ext
    intro X
    rw [(rep' L₁ h1).2 X, (rep' L₂ h2).2 X, hu, hv]
  · intro L₁ h1 L₂ h2 L₃ h3 p hp1 hp2 hp3
    have e1 := ((rep' L₁ h1).2 p).1 hp1
    have e2 := ((rep' L₂ h2).2 p).1 hp2
    have e3 := ((rep' L₃ h3).2 p).1 hp3
    have k1 : ((uL L₂ - uL L₁) * (vL L₃ - vL L₁) - (vL L₂ - vL L₁) * (uL L₃ - uL L₁)) *
        (p 0 - o 0) = 0 := by
      linear_combination (vL L₃ - vL L₁) * (e2 - e1) - (vL L₂ - vL L₁) * (e3 - e1)
    have k2 : ((uL L₂ - uL L₁) * (vL L₃ - vL L₁) - (vL L₂ - vL L₁) * (uL L₃ - uL L₁)) *
        (p 1 - o 1) = 0 := by
      linear_combination (uL L₂ - uL L₁) * (e3 - e1) - (uL L₃ - uL L₁) * (e2 - e1)
    by_contra hdet
    have hx := (mul_eq_zero.1 k1).resolve_left hdet
    have hy := (mul_eq_zero.1 k2).resolve_left hdet
    rw [hx, hy] at e1
    simp at e1
  · intro p hp q hq h0 h1
    obtain ⟨f0, f1⟩ := inv_inj _ _ _ _ (hpos p hp) (hpos q hq) h0 h1
    apply pt_ext <;> linarith
  · intro L hL p hr
    rw [(rep' L hL).2 p]
    exact circle_iff (uL L) (vL L) (p 0 - o 0) (p 1 - o 1) hr
