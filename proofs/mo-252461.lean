import OMAStatements.S_mo_252461

namespace ZetaAux

open Set OMA.S_mo_252461

theorem sp_eq (x y : ℝ) : squarePower (x, y) =
    if y ≤ x then (if 2 * y ≤ x then (x, 4 * y - x) else (3 * x - 4 * y, x))
    else (if y ≤ 2 * x then (-y, 4 * x - 3 * y) else (y - 4 * x, -y)) := by
  simp only [squarePower]

theorem sp_cont : Continuous (fun p : ℝ × ℝ => squarePower (max p.1 0, max p.2 0)) := by
  simp only [sp_eq]
  refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
  · refine Continuous.if_le ?_ ?_ ?_ ?_ ?_ <;> first | fun_prop | skip
    intro p h
    have h0 : 0 ≤ max p.1 0 := le_max_right _ _
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith
  · refine Continuous.if_le ?_ ?_ ?_ ?_ ?_ <;> first | fun_prop | skip
    intro p h
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith
  · fun_prop
  · fun_prop
  · intro p h
    have h0 : 0 ≤ max p.1 0 := le_max_right _ _
    split_ifs <;> first | (exfalso; linarith) | (refine Prod.ext ?_ ?_ <;> simp only <;> linarith)

theorem sp_surj (u v : ℝ) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (hv1 : -1 ≤ v) (hv2 : v ≤ 1) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, squarePower p = (u, v) := by
  have hC : u ≤ v → v < -u → ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, squarePower p = (u, v) := by
    intro h1 h2
    refine ⟨((v - 3 * u) / 4, -u), ?_, ?_⟩
    · simp only [Set.mem_prod, Set.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [sp_eq]
      split_ifs <;> first | (exfalso; linarith) | (refine Prod.ext ?_ ?_ <;> simp only <;> linarith)
  rcases lt_or_ge u v with h1 | h1
  · rcases lt_or_ge v (-u) with h2 | h2
    · exact hC h1.le h2
    · refine ⟨(v, (3 * v - u) / 4), ?_, ?_⟩
      · simp only [Set.mem_prod, Set.mem_Icc]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rw [sp_eq]
        split_ifs <;> first | (exfalso; linarith) | (refine Prod.ext ?_ ?_ <;> simp only <;> linarith)
  · rcases lt_or_ge v (-u) with h2 | h2
    · rcases lt_or_ge v u with h3 | h3
      · refine ⟨((-v - u) / 4, -v), ?_, ?_⟩
        · simp only [Set.mem_prod, Set.mem_Icc]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        · rw [sp_eq]
          split_ifs <;> first | (exfalso; linarith) | (refine Prod.ext ?_ ?_ <;> simp only <;> linarith)
      · exact hC (by linarith) h2
    · refine ⟨(u, (u + v) / 4), ?_, ?_⟩
      · simp only [Set.mem_prod, Set.mem_Icc]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rw [sp_eq]
        split_ifs <;> first | (exfalso; linarith) | (refine Prod.ext ?_ ?_ <;> simp only <;> linarith)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  intro S T
  show ContinuousOn OMA.S_mo_252461.squarePower (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) ∧
    OMA.S_mo_252461.squarePower '' (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) =
      Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1 ∧
    OMA.S_mo_252461.squarePower (0, 0) = (0, 0) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, OMA.S_mo_252461.squarePower (t, 0) = OMA.S_mo_252461.squarePower (0, t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ZetaAux.sp_cont.continuousOn.congr ?_
    rintro ⟨x, y⟩ ⟨⟨hx, -⟩, ⟨hy, -⟩⟩
    simp only [Set.mem_Icc] at hx hy
    simp only [max_eq_left hx, max_eq_left hy]
  · ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hq⟩
      have hx0' : 0 ≤ x := hx0
      have hx1' : x ≤ 1 := hx1
      have hy0' : 0 ≤ y := hy0
      have hy1' : y ≤ 1 := hy1
      rw [← hq, ZetaAux.sp_eq]
      simp only [Set.mem_prod, Set.mem_Icc]
      split_ifs <;> (refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      exact ZetaAux.sp_surj u v hu1 hu2 hv1 hv2
  · rw [ZetaAux.sp_eq]; norm_num
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0; rfl
    · rw [ZetaAux.sp_eq, ZetaAux.sp_eq]
      have h1 : ¬ ((t : ℝ) ≤ 0) := not_le.2 hpos
      simp [h1, hpos.le]
