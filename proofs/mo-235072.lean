import OMAStatements.S_mo_235072
import Mathlib

open OMA.S_mo_235072

namespace ZetaAux235072

theorem descend_map (L : Frac → Frac) (hL : ∀ u v, L (mediant u v) = mediant (L u) (L v)) :
    ∀ (w : List Bool) (u v : Frac), descend w (L u) (L v) = L (descend w u v) := by
  intro w
  induction w with
  | nil => intro u v; simp [descend, hL]
  | cons b w ih =>
    intro u v
    cases b
    · simp [descend, ← hL, ih]
    · simp [descend, ← hL, ih]

theorem descend_bound :
    ∀ (w : List Bool) (u v : Frac),
      (0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ 0 < u.2) → (0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ 0 < v.2) →
      (0 ≤ (descend w u v).1 ∧ (descend w u v).1 ≤ (descend w u v).2 ∧ 0 < (descend w u v).2) := by
  intro w
  induction w with
  | nil =>
    intro u v hu hv
    simp only [descend, mediant]
    omega
  | cons b w ih =>
    intro u v hu hv
    cases b
    · simp only [descend]
      apply ih u _ hu
      simp only [mediant]
      omega
    · simp only [descend]
      apply ih _ v _ hv
      simp only [mediant]
      omega

def L1 (p : Frac) : Frac := (p.1, p.1 + p.2)
def L2 (p : Frac) : Frac := (p.2, 2 * p.2 - p.1)

theorem box_false (w : List Bool) : box (false :: w) = box w / (1 + box w) := by
  have hb := descend_bound w (0, 1) (1, 1) (by simp) (by simp)
  have h1 : descend (false :: w) (0, 1) (1, 1) = L1 (descend w (0, 1) (1, 1)) := by
    rw [← descend_map L1 (by intro u v; simp [L1, mediant]; ring)]
    simp [descend, mediant, L1]
  unfold box
  rw [h1]
  obtain ⟨h0, hle, hpos⟩ := hb
  set p := descend w (0, 1) (1, 1)
  have hm : (0 : ℚ) < p.2 := by exact_mod_cast hpos
  have hn : (0 : ℚ) ≤ p.1 := by exact_mod_cast h0
  have hs : (0 : ℚ) < p.1 + p.2 := by linarith
  simp only [value, L1]
  push_cast
  field_simp
  ring

theorem box_true (w : List Bool) : box (true :: w) = 1 / (2 - box w) := by
  have hb := descend_bound w (0, 1) (1, 1) (by simp) (by simp)
  have h1 : descend (true :: w) (0, 1) (1, 1) = L2 (descend w (0, 1) (1, 1)) := by
    rw [← descend_map L2 (by intro u v; simp [L2, mediant]; ring)]
    simp [descend, mediant, L2]
  unfold box
  rw [h1]
  obtain ⟨h0, hle, hpos⟩ := hb
  set p := descend w (0, 1) (1, 1)
  have hm : (0 : ℚ) < p.2 := by exact_mod_cast hpos
  have hn : (0 : ℚ) ≤ p.1 := by exact_mod_cast h0
  have hnm : (p.1 : ℚ) ≤ p.2 := by exact_mod_cast hle
  have hs : (0 : ℚ) < 2 * p.2 - p.1 := by linarith
  simp only [value, L2]
  push_cast
  have h2 : (2 : ℚ) - p.1 / p.2 = (2 * p.2 - p.1) / p.2 := by field_simp
  rw [h2]
  field_simp

theorem dyadic_bound : ∀ w, 0 < dyadic w ∧ dyadic w < 1 := by
  intro w
  induction w with
  | nil => simp [dyadic]; norm_num
  | cons b w ih =>
    obtain ⟨h1, h2⟩ := ih
    cases b
    · simp only [dyadic]; constructor <;> linarith
    · simp only [dyadic]; constructor <;> linarith

theorem dyadic_inj : ∀ w1 w2, dyadic w1 = dyadic w2 → w1 = w2 := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 h
    cases w2 with
    | nil => rfl
    | cons b w =>
      have hb := dyadic_bound w
      cases b <;> simp only [dyadic] at h <;> linarith [hb.1, hb.2]
  | cons b w ih =>
    intro w2 h
    have hb := dyadic_bound w
    cases w2 with
    | nil =>
      cases b <;> simp only [dyadic] at h <;> linarith [hb.1, hb.2]
    | cons b' w' =>
      have hb' := dyadic_bound w'
      cases b <;> cases b' <;> simp only [dyadic] at h
      · have : dyadic w = dyadic w' := by linarith
        rw [ih w' this]
      · linarith [hb.1, hb.2, hb'.1, hb'.2]
      · linarith [hb.1, hb.2, hb'.1, hb'.2]
      · have : dyadic w = dyadic w' := by linarith
        rw [ih w' this]

theorem dyadic_surj : ∀ n k : ℕ, k < 2 ^ n → ∃ w, dyadic w = ((2 * k + 1 : ℕ) : ℚ) / 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    exact ⟨[], by simp [dyadic]⟩
  | succ n ih =>
    intro k hk
    by_cases hlt : k < 2 ^ n
    · obtain ⟨w, hw⟩ := ih k hlt
      refine ⟨false :: w, ?_⟩
      simp only [dyadic, hw]
      push_cast
      ring
    · have hlt := not_lt.mp hlt
      have hk' : k - 2 ^ n < 2 ^ n := by
        have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      obtain ⟨w, hw⟩ := ih (k - 2 ^ n) hk'
      refine ⟨true :: w, ?_⟩
      simp only [dyadic, hw]
      have hcast : ((k - 2 ^ n : ℕ) : ℚ) = (k : ℚ) - 2 ^ n := by
        rw [Nat.cast_sub hlt]; push_cast; ring
      push_cast [hcast]
      field_simp
      ring

end ZetaAux235072

theorem OMA.solution : type_of% @OMA.S_mo_235072.main := by
  refine ⟨?_, ZetaAux235072.box_false, ZetaAux235072.box_true, ZetaAux235072.dyadic_inj,
    ZetaAux235072.dyadic_surj⟩
  simp [box, descend, mediant, value]
