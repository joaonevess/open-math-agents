import OMAStatements.S_mo_410630

namespace ZetaAux

def cc (r : ℕ) : ℤ := if r = 0 ∨ r = 1 then 1 else if r = 2 then -1 else 0

def gZ (r : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (cc r)

lemma gZ_apply (r : ℕ) (x : ℤ) : gZ r x = cc r * x := rfl

lemma cc_zero : cc 0 = 1 := by simp [cc]
lemma cc_one : cc 1 = 1 := by simp [cc]
lemma cc_two : cc 2 = -1 := by simp [cc]
lemma cc_ge (r : ℕ) (h : 3 ≤ r) : cc r = 0 := by
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  have h2 : r ≠ 2 := by omega
  simp [cc, h0, h1, h2]

lemma sum_cc (n : ℕ) : ∑ r ∈ Finset.range (n + 3), cc r = 1 := by
  induction n with
  | zero => simp [Finset.sum_range_succ, cc_zero, cc_one, cc_two]
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Finset.sum_range_succ, ih, cc_ge _ (by omega)]
    simp

lemma A6_Z : OMA.S_mo_410630.A6 ℤ gZ := by
  refine ⟨fun A => ⟨3, fun r hr => by simp [gZ_apply, cc_ge r hr]⟩, ?_, ?_⟩
  · intro A N hN
    rcases N with _ | _ | _ | n
    · have h0 := hN 0 le_rfl
      simp [gZ_apply, cc_zero] at h0
      simp [h0]
    · simp [gZ_apply, cc_zero]
    · have h2 := hN 2 le_rfl
      simp [gZ_apply, cc_two] at h2
      simp [gZ_apply, h2]
    · simp only [gZ_apply]
      rw [← Finset.sum_mul, sum_cc]
      simp
  · intro lam _ A r
    simp only [gZ_apply]
    constructor <;> ring

lemma notUnique_Z : ¬ OMA.S_mo_410630.Unique ℤ gZ := by
  intro h
  have key := h (1 : ℤ) 2 (fun r => if r = 1 then 1 else 0)
    (by
      intro r
      by_cases hr : r = 1
      · subst hr
        exact ⟨1, by simp [gZ_apply, cc_one]⟩
      · exact ⟨0, by simp [hr]⟩)
    (by simp) 0 (by norm_num)
  simp [gZ_apply, cc_zero] at key

def gP (r : ℕ) : ℤ × ℤ →+ ℤ × ℤ :=
  if r = 0 then (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)
  else if r = 1 then (AddMonoidHom.inr ℤ ℤ).comp (AddMonoidHom.snd ℤ ℤ) else 0

lemma gP_zero (x : ℤ × ℤ) : gP 0 x = (x.1, 0) := by simp [gP]
lemma gP_one (x : ℤ × ℤ) : gP 1 x = (0, x.2) := by simp [gP]
lemma gP_ge (r : ℕ) (h : 2 ≤ r) (x : ℤ × ℤ) : gP r x = 0 := by
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  simp [gP, h0, h1]

lemma sumP (A : ℤ × ℤ) (n : ℕ) : ∑ r ∈ Finset.range (n + 2), gP r A = A := by
  induction n with
  | zero => ext <;> simp [Finset.sum_range_succ, gP_zero, gP_one]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Finset.sum_range_succ, ih, gP_ge _ (by omega)]
    simp

lemma A6_P : OMA.S_mo_410630.A6 (ℤ × ℤ) gP := by
  refine ⟨fun A => ⟨2, fun r hr => gP_ge r hr A⟩, ?_, ?_⟩
  · intro A N hN
    rcases N with _ | _ | n
    · have h0 := hN 0 le_rfl
      have h1 := hN 1 (by omega)
      rw [gP_zero] at h0
      rw [gP_one] at h1
      simp only [Prod.mk_eq_zero] at h0 h1
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Prod.ext h0.1 h1.2
    · have h1 := hN 1 le_rfl
      rw [gP_one] at h1
      simp only [Prod.mk_eq_zero] at h1
      ext <;> simp [gP_zero, h1.2]
    · exact (sumP A n).symm
  · intro lam hlam A r
    rw [gP_zero] at hlam
    have h2 : lam.2 = 0 := by
      have := congrArg Prod.snd hlam
      simpa using this.symm
    refine ⟨?_, mul_comm _ _⟩
    rcases r with _ | _ | r
    · ext <;> simp [gP_zero, Prod.mul_def, h2]
    · ext <;> simp [gP_one, Prod.mul_def, h2]
    · rw [gP_ge _ (by omega), gP_ge _ (by omega)]; simp

lemma Unique_P : OMA.S_mo_410630.Unique (ℤ × ℤ) gP := by
  intro A N B hB hA r hr
  have hB0 : (B 0).2 = 0 := by
    obtain ⟨x, hx⟩ := hB 0
    rw [← hx, gP_zero]
  have hB1 : (B 1).1 = 0 := by
    obtain ⟨x, hx⟩ := hB 1
    rw [← hx, gP_one]
  have hBr : ∀ r, 2 ≤ r → B r = 0 := by
    intro r hr
    obtain ⟨x, hx⟩ := hB r
    rw [← hx, gP_ge r hr]
  have s1 : ∀ N, 1 ≤ N → (∑ r ∈ Finset.range N, B r).1 = (B 0).1 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_range_succ, Prod.fst_add, ih]
      rcases Nat.lt_or_ge N 2 with h | h
      · have : N = 1 := by omega
        subst this; simp [hB1]
      · simp [hBr N h]
  have s2 : ∀ N, 2 ≤ N → (∑ r ∈ Finset.range N, B r).2 = (B 1).2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [Finset.sum_range_succ, hB0]
    | succ N hN ih =>
      rw [Finset.sum_range_succ, Prod.snd_add, ih, hBr N hN]
      simp
  rcases r with _ | _ | r
  · rw [gP_zero, hA]
    ext
    · simp [s1 N (by omega)]
    · simp [hB0]
  · rw [gP_one, hA]
    ext
    · simp [hB1]
    · simp [s2 N (by omega)]
  · rw [gP_ge _ (by omega), hBr _ (by omega)]

end ZetaAux

open ZetaAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  rintro (h | h | h)
  · exact notUnique_Z (h ℤ gZ A6_Z)
  · have := h (ℤ × ℤ) gP A6_P Unique_P
    obtain ⟨x, hx⟩ := this
    rw [gP_zero] at hx
    have := congrArg Prod.snd hx
    simp at this
  · have := h (ℤ × ℤ) gP A6_P Unique_P 1 one_ne_zero (0, 1) ⟨(0, 1), by simp [gP_one]⟩ ?_
    · simp at this
    · intro A s
      refine ⟨?_, mul_comm _ _⟩
      rcases s with _ | _ | s
      · ext <;> simp [gP_zero, Prod.mul_def]
      · ext <;> simp [gP_one, Prod.mul_def]
      · rw [gP_ge _ (by omega), gP_ge _ (by omega)]; simp
