import OMAStatements.S_mo_416255

namespace Z416255

open OMA.S_mo_416255

noncomputable def qp (q : ℝ) (n : ℕ) : ℝ := ∏ m ∈ Finset.Icc 1 n, (1 - q ^ m)

section
variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

theorem g_ne (m : ℕ) (hm : 1 ≤ m) : 1 - q ^ m ≠ 0 := by
  have := pow_lt_one₀ hq0.le hq1 (by omega : m ≠ 0)
  linarith

theorem qp_ne (n : ℕ) : qp q n ≠ 0 := by
  unfold qp
  rw [Finset.prod_ne_zero_iff]
  intro m hm
  exact g_ne hq0 hq1 m (Finset.mem_Icc.mp hm).1

theorem qp_succ (n : ℕ) : qp q (n + 1) = qp q n * (1 - q ^ (n + 1)) := by
  unfold qp
  exact Finset.prod_Icc_succ_top (by omega) _

theorem P_lemma (a s : ℕ) :
    (∏ j ∈ Finset.Icc 1 s, (1 - q ^ (a + j))) * qp q a = qp q (a + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← add_assoc, qp_succ hq0 hq1, ← ih]
    ring

theorem tele (c t : ℕ) (hc : 1 ≤ c) :
    (∏ k ∈ Finset.Icc 1 t, (1 - q ^ (c + k)) / (1 - q ^ (c + k - 1)))
      = (1 - q ^ (c + t)) / (1 - q ^ c) := by
  induction t with
  | zero => simp [div_self (g_ne hq0 hq1 c hc)]
  | succ t ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, show c + (t + 1) - 1 = c + t by omega]
    have h1 := g_ne hq0 hq1 c hc
    have h2 := g_ne hq0 hq1 (c + t) (by omega)
    field_simp

theorem qfact_eq (m : ℕ) : qfact q m = qp q m / (1 - q) ^ m := by
  unfold qfact qint qp
  rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
  simp

theorem qfact_ne (m : ℕ) : qfact q m ≠ 0 := by
  rw [qfact_eq hq0 hq1]
  have : (1 - q) ≠ 0 := by linarith
  exact div_ne_zero (qp_ne hq0 hq1 m) (pow_ne_zero _ this)

theorem phi_ne (n : ℕ) : phi q n ≠ 0 := by
  unfold phi
  rw [Finset.prod_ne_zero_iff]
  intro m _
  exact qfact_ne hq0 hq1 m

theorem phi_succ (n : ℕ) : phi q (n + 1) = phi q n * qfact q n := by
  unfold phi
  exact Finset.prod_range_succ _ _

theorem layer (r s t : ℕ) :
    (∏ j ∈ Finset.Icc 1 s, ∏ k ∈ Finset.Icc 1 t,
      (1 - q ^ ((r + 1) + j + k - 1)) / (1 - q ^ ((r + 1) + j + k - 2)))
      = qfact q (r + s + t) * qfact q r / (qfact q (r + s) * qfact q (r + t)) := by
  have hA : ∀ j ∈ Finset.Icc 1 s, (∏ k ∈ Finset.Icc 1 t,
      (1 - q ^ ((r + 1) + j + k - 1)) / (1 - q ^ ((r + 1) + j + k - 2)))
      = (1 - q ^ ((r + t) + j)) / (1 - q ^ (r + j)) := by
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have : ∀ k ∈ Finset.Icc 1 t, (1 - q ^ ((r + 1) + j + k - 1)) / (1 - q ^ ((r + 1) + j + k - 2))
        = (1 - q ^ ((r + j) + k)) / (1 - q ^ ((r + j) + k - 1)) := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [show (r + 1) + j + k - 1 = (r + j) + k by omega,
        show (r + 1) + j + k - 2 = (r + j) + k - 1 by omega]
    rw [Finset.prod_congr rfl this, tele hq0 hq1 (r + j) t (by omega)]
    rw [show r + j + t = r + t + j by ring]
  rw [Finset.prod_congr rfl hA, Finset.prod_div_distrib]
  have e1 := P_lemma hq0 hq1 (r + t) s
  have e2 := P_lemma hq0 hq1 r s
  have n1 := qp_ne hq0 hq1 (r + t)
  have n2 := qp_ne hq0 hq1 r
  have n3 := qp_ne hq0 hq1 (r + t + s)
  have n4 := qp_ne hq0 hq1 (r + s)
  have hu : (1 - q) ≠ 0 := by linarith
  rw [show r + t + s = r + s + t by ring] at e1 n3
  rw [qfact_eq hq0 hq1, qfact_eq hq0 hq1, qfact_eq hq0 hq1, qfact_eq hq0 hq1]
  have p1 : ∏ j ∈ Finset.Icc 1 s, (1 - q ^ (r + t + j)) = qp q (r + s + t) / qp q (r + t) := by
    rw [eq_div_iff n1, e1]
  have p2 : ∏ j ∈ Finset.Icc 1 s, (1 - q ^ (r + j)) = qp q (r + s) / qp q r := by
    rw [eq_div_iff n2, e2]
  rw [p1, p2]
  have : (1 - q) ^ (r + s + t) * (1 - q) ^ r = (1 - q) ^ (r + s) * (1 - q) ^ (r + t) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  field_simp
  linear_combination (qp q (r + s + t) * qp q r * qp q (r + s) * qp q (r + t)) * this

end

theorem mainproof : ∀ q : ℝ, 0 < q → q < 1 → ∀ r s t : ℕ,
    box q r s t = phi q (r + s + t) * phi q r * phi q s * phi q t /
      (phi q (r + s) * phi q (r + t) * phi q (s + t)) := by
  intro q hq0 hq1 r s t
  have h1 := phi_ne hq0 hq1 (s + t)
  have h2 := phi_ne hq0 hq1 s
  have h3 := phi_ne hq0 hq1 t
  induction r with
  | zero =>
    have h0 : phi q 0 = 1 := by simp [phi]
    have hb : box q 0 s t = 1 := by simp [box]
    rw [hb]
    simp only [zero_add, h0]
    field_simp
  | succ r ih =>
    have hbox : box q (r + 1) s t = box q r s t *
        ∏ j ∈ Finset.Icc 1 s, ∏ k ∈ Finset.Icc 1 t,
          (1 - q ^ ((r + 1) + j + k - 1)) / (1 - q ^ ((r + 1) + j + k - 2)) := by
      unfold box
      rw [Finset.prod_Icc_succ_top (by omega)]
    rw [hbox, ih, layer hq0 hq1 r s t]
    have n1 := phi_ne hq0 hq1 (r + s + t)
    have n2 := phi_ne hq0 hq1 r
    have n3 := phi_ne hq0 hq1 (r + s)
    have n4 := phi_ne hq0 hq1 (r + t)
    have m1 := qfact_ne hq0 hq1 (r + s + t)
    have m2 := qfact_ne hq0 hq1 r
    have m3 := qfact_ne hq0 hq1 (r + s)
    have m4 := qfact_ne hq0 hq1 (r + t)
    rw [show r + 1 + s + t = (r + s + t) + 1 by ring, show r + 1 + s = (r + s) + 1 by ring,
      show r + 1 + t = (r + t) + 1 by ring, phi_succ hq0 hq1 (r + s + t), phi_succ hq0 hq1 r,
      phi_succ hq0 hq1 (r + s), phi_succ hq0 hq1 (r + t)]
    field_simp

end Z416255

theorem OMA.solution : type_of% @OMA.S_mo_416255.main := Z416255.mainproof
