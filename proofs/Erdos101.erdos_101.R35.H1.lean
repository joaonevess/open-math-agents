import OMAReductions.R_Erdos101_erdos_101_R35

namespace A7E101

open EuclideanGeometry

lemma ext2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma line_mem (p q x : ℝ²) (hpq : p ≠ q) :
    x ∈ line[ℝ, p, q] ↔ -(q 1 - p 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hcoord : ∀ (r : ℝ) (i : Fin 2), (AffineMap.lineMap p q r : ℝ²) i = p i + r * (q i - p i) := by
    intro r i
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    ring
  constructor
  · rintro ⟨r, rfl⟩
    rw [hcoord, hcoord]
    ring
  · intro h
    by_cases h0 : q 0 = p 0
    · have h1 : q 1 ≠ p 1 := by
        intro h1
        exact hpq (ext2 h0.symm h1.symm)
      have h1' : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1
      refine ⟨(x 1 - p 1) / (q 1 - p 1), ext2 ?_ ?_⟩
      · rw [hcoord, h0, sub_self, mul_zero, add_zero]
        rw [h0, sub_self, zero_mul, add_zero] at h
        have := mul_eq_zero.mp h
        rcases this with h2 | h2
        · exact absurd (neg_eq_zero.mp h2) h1'
        · linarith
      · rw [hcoord]
        field_simp
        ring
    · have h0' : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
      refine ⟨(x 0 - p 0) / (q 0 - p 0), ext2 ?_ ?_⟩
      · rw [hcoord]
        field_simp
        ring
      · rw [hcoord]
        field_simp
        linarith

lemma exists_pair (S : Set ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor 4 S) :
    ∃ pq : ℝ² × ℝ², pq.1 ≠ pq.2 ∧ L = line[ℝ, pq.1, pq.2] := by
  obtain ⟨⟨p, _, q, _, hpq, h⟩, _⟩ := hL
  exact ⟨(p, q), hpq, h.symm⟩

lemma exists_center (S : Finset ℝ²) :
    ∃ o : ℝ², Set.InjOn (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) (S : Set ℝ²) := by
  classical
  let P : ℝ² × ℝ² → Polynomial ℝ := fun pq =>
    Polynomial.C (pq.1 0 ^ 2 + pq.1 1 ^ 2 - pq.2 0 ^ 2 - pq.2 1 ^ 2) +
      Polynomial.C (-2 * (pq.1 0 - pq.2 0)) * Polynomial.X +
      Polynomial.C (-2 * (pq.1 1 - pq.2 1)) * Polynomial.X ^ 2
  have hP : ∀ pq : ℝ² × ℝ², pq.1 ≠ pq.2 → P pq ≠ 0 := by
    intro pq hne hzero
    have c1 := congrArg (fun f => Polynomial.coeff f 1) hzero
    have c2 := congrArg (fun f => Polynomial.coeff f 2) hzero
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at c1 c2
    norm_num at c1 c2
    apply hne
    exact ext2 (by linarith) (by linarith)
  have hev : ∀ (pq : ℝ² × ℝ²) (t : ℝ), (P pq).eval t =
      ((pq.1 0 - t) ^ 2 + (pq.1 1 - t ^ 2) ^ 2) - ((pq.2 0 - t) ^ 2 + (pq.2 1 - t ^ 2) ^ 2) := by
    intro pq t
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  let pairs := (S ×ˢ S).filter (fun pq : ℝ² × ℝ² => pq.1 ≠ pq.2)
  let Bad : Set ℝ := ⋃ pq ∈ pairs, {t | (P pq).IsRoot t}
  have hfin : Bad.Finite := by
    refine Set.Finite.biUnion pairs.finite_toSet fun pq hpq => ?_
    have hpq' := (Finset.mem_filter.mp hpq).2
    exact Polynomial.finite_setOfPred_isRoot (hP pq hpq')
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨!₂[t, t ^ 2], ?_⟩
  intro p hp q hq heq
  by_contra hne
  apply ht
  have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
  refine Set.mem_biUnion hmem ?_
  show (P (p, q)).IsRoot t
  rw [Polynomial.IsRoot.def, hev]
  change (p 0 - t) ^ 2 + (p 1 - t ^ 2) ^ 2 = (q 0 - t) ^ 2 + (q 1 - t ^ 2) ^ 2 at heq
  change (p 0 - t) ^ 2 + (p 1 - t ^ 2) ^ 2 - ((q 0 - t) ^ 2 + (q 1 - t ^ 2) ^ 2) = 0
  linarith

end A7E101

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R35.H1 := by
  intro S B hB
  classical
  obtain ⟨o, ho⟩ := A7E101.exists_center S
  let pr : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : ∃ pq : ℝ² × ℝ², pq.1 ≠ pq.2 ∧ L = line[ℝ, pq.1, pq.2] then Classical.choose h else (0, 0)
  let A : AffineSubspace ℝ ℝ² → ℝ := fun L => -((pr L).2 1 - (pr L).1 1)
  let Bc : AffineSubspace ℝ ℝ² → ℝ := fun L => (pr L).2 0 - (pr L).1 0
  let C : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    A L * ((pr L).1 0 - o 0) + Bc L * ((pr L).1 1 - o 1)
  refine ⟨o, A, Bc, C, ho, fun L hL => ?_⟩
  have hex := A7E101.exists_pair _ L (hB L hL)
  have hpr : pr L = Classical.choose hex := dif_pos hex
  have hspec := Classical.choose_spec hex
  rw [← hpr] at hspec
  obtain ⟨hne, hLeq⟩ := hspec
  set p := (pr L).1 with hp
  set q := (pr L).2 with hq
  have hA : A L = -(q 1 - p 1) := rfl
  have hBc : Bc L = q 0 - p 0 := rfl
  have hC : C L = A L * (p 0 - o 0) + Bc L * (p 1 - o 1) := rfl
  have hmemL : ∀ x : ℝ², x ∈ L ↔ A L * (x 0 - o 0) + Bc L * (x 1 - o 1) = C L := by
    intro x
    have h1 : x ∈ L ↔ -(q 1 - p 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1) = 0 := by
      rw [hLeq]
      exact A7E101.line_mem p q x hne
    rw [h1, hC, hA, hBc]
    constructor
    · intro h; linarith
    · intro h; linarith
  have hpos : 0 < A L ^ 2 + Bc L ^ 2 := by
    rw [hA, hBc]
    by_contra hle
    push Not at hle
    have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have h1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    exact hne (A7E101.ext2 (by linarith) (by linarith))
  refine ⟨hpos, hmemL, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' := (hmemL x).mp hx
    have hy' := (hmemL y).mp hy
    simp only at hxy
    set a := A L
    set b := Bc L
    have u0 : (a ^ 2 + b ^ 2) * (x 0 - y 0) = 0 := by linear_combination a * (hx' - hy') + b * hxy
    have u1 : (a ^ 2 + b ^ 2) * (x 1 - y 1) = 0 := by linear_combination b * (hx' - hy') - a * hxy
    have hne0 : a ^ 2 + b ^ 2 ≠ 0 := hpos.ne'
    have v0 := (mul_eq_zero.mp u0).resolve_left hne0
    have v1 := (mul_eq_zero.mp u1).resolve_left hne0
    exact A7E101.ext2 (by linarith) (by linarith)
  · intro x hx
    have hx' := (hmemL x).mp (by exact hx)
    rw [← hx']
    ring
