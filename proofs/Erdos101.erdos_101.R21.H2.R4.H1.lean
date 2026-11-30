import OMAReductions.R_Erdos101_erdos_101_R21_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R21.H2.R4.H1
-- In sheared coordinates the line through p, q in S is the graph of sigma(p, q)
-- (shear_mem_line_iff_graph); psi maps a slope-intercept pair back to its line, so sigma(p, q) is
-- determined by the line. L4 = sigma of the pairs spanning a four-point line. A K_{2,3}
-- configuration (a, c, b1, b2, b3) of S maps under the shear to one of P: the hinge lines through
-- b_i are distinct, pass through the same point and so have different slopes. Five points of S on
-- one graph would be collinear.

namespace A9Erdos101TransferR21

open EuclideanGeometry

noncomputable def pt (c m b u : ℝ) : ℝ² := !₂[u - c * (m * u + b), m * u + b]

lemma pt0 (c m b u : ℝ) : pt c m b u 0 = u - c * (m * u + b) := by simp [pt]

lemma pt1 (c m b u : ℝ) : pt c m b u 1 = m * u + b := by simp [pt]

lemma lineMap_pt (c m b t : ℝ) :
    AffineMap.lineMap (pt c m b 0) (pt c m b 1) t = pt c m b t := by
  ext i
  fin_cases i
  · simp [AffineMap.lineMap_apply, pt0]
    ring
  · simp [AffineMap.lineMap_apply, pt1]
    ring

lemma graph_iff (c m b : ℝ) (x : ℝ²) :
    x ∈ line[ℝ, pt c m b 0, pt c m b 1] ↔ x 1 = m * (x 0 + c * x 1) + b := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp_rw [lineMap_pt]
  constructor
  · rintro ⟨t, rfl⟩
    rw [pt0, pt1]
    ring
  · intro h
    refine ⟨x 0 + c * x 1, ?_⟩
    ext i
    fin_cases i
    · show pt c m b (x 0 + c * x 1) 0 = x 0
      rw [pt0, ← h]
      ring
    · show pt c m b (x 0 + c * x 1) 1 = x 1
      rw [pt1, ← h]

noncomputable def psi (c : ℝ) (l : ℝ × ℝ) : AffineSubspace ℝ ℝ² :=
  line[ℝ, pt c l.1 l.2 0, pt c l.1 l.2 1]

noncomputable def sigma (c : ℝ) (pq : ℝ² × ℝ²) : ℝ × ℝ :=
  ((pq.2 1 - pq.1 1) / ((pq.2 0 + c * pq.2 1) - (pq.1 0 + c * pq.1 1)),
    pq.1 1 - (pq.2 1 - pq.1 1) / ((pq.2 0 + c * pq.2 1) - (pq.1 0 + c * pq.1 1)) *
      (pq.1 0 + c * pq.1 1))

lemma psi_inj (c : ℝ) : Function.Injective (psi c) := by
  intro l l' h
  have h0 : pt c l.1 l.2 0 ∈ psi c l' := h ▸ left_mem_affineSpan_pair ℝ _ _
  have h1 : pt c l.1 l.2 1 ∈ psi c l' := h ▸ right_mem_affineSpan_pair ℝ _ _
  rw [psi, graph_iff, pt0, pt1] at h0 h1
  have e0 : l.2 = l'.2 := by
    ring_nf at h0
    linarith
  have e1 : l.1 = l'.1 := by
    ring_nf at h1
    linarith
  exact Prod.ext e1 e0

lemma mem_line_iff (c : ℝ) {p q : ℝ²} (habsc : p 0 + c * p 1 ≠ q 0 + c * q 1) (x : ℝ²) :
    x ∈ line[ℝ, p, q] ↔ x 1 = (sigma c (p, q)).1 * (x 0 + c * x 1) + (sigma c (p, q)).2 :=
  OMA.R_Erdos101_erdos_101_R21_H2_R4.shear_mem_line_iff_graph habsc

lemma psi_sigma (c : ℝ) {p q : ℝ²} (habsc : p 0 + c * p 1 ≠ q 0 + c * q 1) :
    psi c (sigma c (p, q)) = line[ℝ, p, q] := by
  apply SetLike.ext
  intro x
  rw [psi, graph_iff, mem_line_iff c habsc]

end A9Erdos101TransferR21

open EuclideanGeometry A9Erdos101TransferR21 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R4.H1 := by
  intro S t hS hinj P
  let L4 : Finset (ℝ × ℝ) :=
    ((S.offDiag).filter (fun pq => (S.filter (fun x => x ∈ line[ℝ, pq.1, pq.2])).card = 4)).image
      (sigma t)
  have hPcard : ∀ m b : ℝ, (P.filter (fun u => u.2 = m * u.1 + b)).card =
      (S.filter (fun x => x 1 = m * (x 0 + t * x 1) + b)).card := by
    intro m b
    rw [Finset.filter_image,
      Finset.card_image_of_injective _ (OMA.R_Erdos101_erdos_101_R21_H2_R4.shear_inj t)]
  have hLcard : ∀ l ∈ L4, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 4 := by
    intro l hl
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨hpq, hk⟩ := Finset.mem_filter.1 hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.1 hpq
    rw [hPcard, ← hk]
    congr 1
    apply Finset.filter_congr
    intro x _
    exact (mem_line_iff t (hinj _ hp _ hq hne) x).symm
  have hcount : ∀ (p q : ℝ²) (k : ℕ), ((↑(line[ℝ, p, q]) ∩ (S : Set ℝ²)).ncard = k ↔
      (S.filter (fun x => x ∈ line[ℝ, p, q])).card = k) := by
    intro p q k
    rw [← Set.ncard_coe_finset (S.filter (fun x => x ∈ line[ℝ, p, q]))]
    have : (↑(line[ℝ, p, q]) ∩ (S : Set ℝ²)) = ↑(S.filter (fun x => x ∈ line[ℝ, p, q])) := by
      ext x
      simp [and_comm]
    rw [this]
  have hmemL4 : ∀ a b : ℝ², a ∈ S → b ∈ S → a ≠ b →
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) → sigma t (a, b) ∈ L4 := by
    intro a b ha hb hab h
    unfold linesWithPointsFor at h
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2
      ⟨Finset.mem_offDiag.2 ⟨ha, hb, hab⟩, (hcount a b 4).1 h.2⟩, rfl⟩
  have hon : ∀ a b x : ℝ², a ∈ S → b ∈ S → a ≠ b → x ∈ line[ℝ, a, b] →
      x 1 = (sigma t (a, b)).1 * (x 0 + t * x 1) + (sigma t (a, b)).2 :=
    fun a b x ha hb hab hx => (mem_line_iff t (hinj _ ha _ hb hab) x).1 hx
  have hclaim : ∀ a c' b : ℝ², a ∈ S → c' ∈ S → b ∈ S → a ≠ b → b ≠ c' →
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      line[ℝ, a, b] ≠ line[ℝ, b, c'] →
      ∃ l ∈ L4, ∃ r ∈ L4, l.1 ≠ r.1 ∧
        a 1 = l.1 * (a 0 + t * a 1) + l.2 ∧ b 1 = l.1 * (b 0 + t * b 1) + l.2 ∧
        b 1 = r.1 * (b 0 + t * b 1) + r.2 ∧ c' 1 = r.1 * (c' 0 + t * c' 1) + r.2 := by
    intro a c' b ha hc hb hab hbc h1 h2 h3
    have ea := hon a b a ha hb hab (left_mem_affineSpan_pair ℝ _ _)
    have eb := hon a b b ha hb hab (right_mem_affineSpan_pair ℝ _ _)
    have eb' := hon b c' b hb hc hbc (left_mem_affineSpan_pair ℝ _ _)
    have ec := hon b c' c' hb hc hbc (right_mem_affineSpan_pair ℝ _ _)
    refine ⟨sigma t (a, b), hmemL4 a b ha hb hab h1, sigma t (b, c'), hmemL4 b c' hb hc hbc h2,
      ?_, ea, eb, eb', ec⟩
    intro hslope
    apply h3
    have hint : (sigma t (a, b)).2 = (sigma t (b, c')).2 := by
      rw [hslope] at eb
      linarith
    have hsig : sigma t (a, b) = sigma t (b, c') := Prod.ext hslope hint
    rw [← psi_sigma t (hinj _ ha _ hb hab), ← psi_sigma t (hinj _ hb _ hc hbc), hsig]
  have hfinj := OMA.R_Erdos101_erdos_101_R21_H2_R4.shear_inj t
  have hne : ∀ x y : ℝ², x ≠ y → (x 0 + t * x 1, x 1) ≠ (y 0 + t * y 1, y 1) :=
    fun x y hxy h => hxy (hfinj h)
  refine ⟨L4, ?_, hLcard, ?_⟩
  · intro m b
    rw [hPcard]
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlt)
    apply hS (T : Set ℝ²) (fun x hx => (Finset.mem_filter.1 (hT hx)).1) T.finite_toSet
      (by rw [Set.ncard_coe_finset, hTc])
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨pt t m b 0, pt t m b 1 -ᵥ pt t m b 0, ?_⟩
    intro x hx
    have hx' := (Finset.mem_filter.1 (hT hx)).2
    rw [← graph_iff, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx'
    obtain ⟨s, hs⟩ := hx'
    exact ⟨s, by rw [← hs, AffineMap.lineMap_apply]⟩
  · apply Finset.card_le_card_of_injOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      ((q.1 0 + t * q.1 1, q.1 1), (q.2.1 0 + t * q.2.1 1, q.2.1 1),
        (q.2.2.1 0 + t * q.2.2.1 1, q.2.2.1 1), (q.2.2.2.1 0 + t * q.2.2.2.1 1, q.2.2.2.1 1),
        (q.2.2.2.2 0 + t * q.2.2.2.2 1, q.2.2.2.2 1)))
    · intro q hq
      obtain ⟨a, c', b1, b2, b3⟩ := q
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hq
      obtain ⟨⟨ha, hc, hb1, hb2, hb3⟩, hac, h12, h13, h23, hab1, hb1c, hab2, hb2c, hab3, hb3c,
        l1a, l1c, l1ne, l2a, l2c, l2ne, l3a, l3c, l3ne⟩ := hq
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product]
      refine ⟨⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hc,
        Finset.mem_image_of_mem _ hb1, Finset.mem_image_of_mem _ hb2,
        Finset.mem_image_of_mem _ hb3⟩, hne _ _ hac, hne _ _ h12, hne _ _ h13, hne _ _ h23, ?_⟩
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨hne _ _ hab1, hne _ _ hb1c, hclaim a c' b1 ha hc hb1 hab1 hb1c l1a l1c l1ne⟩
      · exact ⟨hne _ _ hab2, hne _ _ hb2c, hclaim a c' b2 ha hc hb2 hab2 hb2c l2a l2c l2ne⟩
      · exact ⟨hne _ _ hab3, hne _ _ hb3c, hclaim a c' b3 ha hc hb3 hab3 hb3c l3a l3c l3ne⟩
    · intro q1 _ q2 _ h
      obtain ⟨a, c', b1, b2, b3⟩ := q1
      obtain ⟨a', c'', b1', b2', b3'⟩ := q2
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩⟩ := h
      have e1 : a = a' := hfinj (Prod.ext h1 h2)
      have e2 : c' = c'' := hfinj (Prod.ext h3 h4)
      have e3 : b1 = b1' := hfinj (Prod.ext h5 h6)
      have e4 : b2 = b2' := hfinj (Prod.ext h7 h8)
      have e5 : b3 = b3' := hfinj (Prod.ext h9 h10)
      subst e1 e2 e3 e4 e5
      rfl
