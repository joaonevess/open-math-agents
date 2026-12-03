import OMAStatements.S_mo_309500

namespace ZetaAux

open OMA.S_mo_309500

def prodSq (a b c d e f : ℕ) : ℚ := triSq a b c * triSq a e f * triSq d b f * triSq d e c

def Chk (a b c d e f : ℕ) : Prop :=
  Adm a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) ∧
  Adm a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) ∧
  Adm d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) ∧
  Adm d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c) ∧
  prodSq a b c d e f * racahSum a b c d e f ^ 2 =
    prodSq a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
      ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) *
    racahSum a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
      ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) ^ 2 ∧
  0 ≤ racahSum a b c d e f * racahSum a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
      ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f)

instance (a b c d e f : ℕ) : Decidable (Chk a b c d e f) := by unfold Chk; infer_instance

def Adm4 (a b c d e f : ℕ) : Prop := Adm a b c ∧ Adm a e f ∧ Adm d b f ∧ Adm d e c

instance (a b c d e f : ℕ) : Decidable (Adm4 a b c d e f) := by unfold Adm4; infer_instance

def Imp (a b c d e f : ℕ) : Prop := Adm4 a b c d e f → Chk a b c d e f

instance (a b c d e f : ℕ) : Decidable (Imp a b c d e f) := by unfold Imp; infer_instance

theorem all_chk : ∀ a, a < 5 → ∀ b, b < 5 → ∀ c, c < 5 → ∀ d, d < 5 → ∀ e, e < 5 → ∀ f, f < 5 →
    Imp a b c d e f := by
  decide +kernel

theorem triSq_nonneg (x y z : ℕ) : 0 ≤ triSq x y z := by
  unfold triSq
  positivity

theorem prodSq_nonneg (a b c d e f : ℕ) : 0 ≤ prodSq a b c d e f := by
  unfold prodSq
  have := triSq_nonneg a b c
  have := triSq_nonneg a e f
  have := triSq_nonneg d b f
  have := triSq_nonneg d e c
  positivity

theorem sqrt_eq (q1 q2 r1 r2 : ℚ) (h1 : 0 ≤ q1) (h2 : 0 ≤ q2) (h : q1 * r1 ^ 2 = q2 * r2 ^ 2)
    (hs : 0 ≤ r1 * r2) :
    Real.sqrt (q1 : ℝ) * (r1 : ℝ) = Real.sqrt (q2 : ℝ) * (r2 : ℝ) := by
  have hq1 : (0 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast h1
  have hq2 : (0 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast h2
  have hh : (q1 : ℝ) * (r1 : ℝ) ^ 2 = (q2 : ℝ) * (r2 : ℝ) ^ 2 := by exact_mod_cast h
  have hss : (0 : ℝ) ≤ (r1 : ℝ) * (r2 : ℝ) := by exact_mod_cast hs
  set x := Real.sqrt (q1 : ℝ) * (r1 : ℝ) with hx
  set y := Real.sqrt (q2 : ℝ) * (r2 : ℝ) with hy
  have hx2 : x ^ 2 = (q1 : ℝ) * (r1 : ℝ) ^ 2 := by
    rw [hx, mul_pow, Real.sq_sqrt hq1]
  have hy2 : y ^ 2 = (q2 : ℝ) * (r2 : ℝ) ^ 2 := by
    rw [hy, mul_pow, Real.sq_sqrt hq2]
  have hxy : 0 ≤ x * y := by
    have : x * y = (Real.sqrt (q1 : ℝ) * Real.sqrt (q2 : ℝ)) * ((r1 : ℝ) * (r2 : ℝ)) := by
      rw [hx, hy]; ring
    rw [this]
    positivity
  have hsq : x ^ 2 = y ^ 2 := by rw [hx2, hy2, hh]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  · have : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have : y = 0 := by rw [h] at this; linarith
    linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_309500.main := by
  intro a b c d e f ha hb hc hd he hf h1 h2 h3 h4
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ :=
    ZetaAux.all_chk a (by omega) b (by omega) c (by omega) d (by omega) e (by omega) f
      (by omega) ⟨h1, h2, h3, h4⟩
  unfold OMA.S_mo_309500.sixj
  rw [if_pos ⟨h1, h2, h3, h4⟩, if_pos ⟨k1, k2, k3, k4⟩]
  have hq1 : (0 : ℚ) ≤ OMA.S_mo_309500.triSq a b c * OMA.S_mo_309500.triSq a e f *
      OMA.S_mo_309500.triSq d b f * OMA.S_mo_309500.triSq d e c := ZetaAux.prodSq_nonneg a b c d e f
  have hq2 := ZetaAux.prodSq_nonneg a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
      ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f)
  exact ZetaAux.sqrt_eq _ _ _ _ hq1 hq2 k5 k6
