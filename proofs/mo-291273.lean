import OMAStatements.S_mo_291273

open OMA.S_mo_291273

namespace ZetaAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contraction (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hstat : ∀ j, ∑ i, π i * P i j = π j) (g : ι → ℝ) :
    energy π (Matrix.mulVec P g) ≤ energy π g := by
  have h1 : ∀ i, (Matrix.mulVec P g i) ^ 2 ≤ ∑ j, P i j * g j ^ 2 := by
    intro i
    have := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le (t := Finset.univ)
      (w := fun j => P i j) (p := g) (fun j _ => hP i j) (hrow i) (fun j _ => Set.mem_univ _)
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using this
  unfold energy
  calc ∑ i, π i * (Matrix.mulVec P g i) ^ 2 ≤ ∑ i, π i * ∑ j, P i j * g j ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hπ i).le
    _ = ∑ j, (∑ i, π i * P i j) * g j ^ 2 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, π j * g j ^ 2 := by simp_rw [hstat]

theorem contraction_pow (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hstat : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) (f : ι → ℝ) :
    energy π (Matrix.mulVec (P ^ k) f) ≤ energy π f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (contraction P π hP hrow hπ hstat _).trans ih

theorem ray_bounds (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hstat : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) :
    0 ≤ sSup (rayleighValues P π k) ∧ sSup (rayleighValues P π k) ≤ 1 := by
  have hle : ∀ a ∈ rayleighValues P π k, a ≤ 1 := by
    rintro a (rfl | ⟨f, _, hf, rfl⟩)
    · norm_num
    · calc energy π (Matrix.mulVec (P ^ k) f) ≤ energy π f :=
            contraction_pow P π hP hrow hπ hstat k f
        _ = 1 := hf
  have h0 : (0:ℝ) ∈ rayleighValues P π k := Or.inl rfl
  exact ⟨le_csSup ⟨1, hle⟩ h0, csSup_le ⟨0, h0⟩ hle⟩

theorem gap_bounds (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hstat : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) :
    0 ≤ gapRatio P π k ∧ gapRatio P π k ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨h0, h1⟩ := ray_bounds P π hP hrow hπ hstat (k + 1)
  unfold gapRatio
  have hk : (0:ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨div_nonneg (by linarith) hk.le, ?_⟩
  gcongr
  linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hP hrow hπ hsum hstat K
  have hg := fun k => ZetaAux.gap_bounds P π hP hrow hπ hstat k
  have hle1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hbddT : BddAbove {a | a = 0 ∨ ∃ k < K, a = gapRatio P π k} := by
    refine ⟨1, ?_⟩
    rintro a (rfl | ⟨k, _, rfl⟩)
    · norm_num
    · exact (hg k).2.trans (hle1 k)
  have hbddP : BddAbove (Set.range (gapRatio P π)) := by
    refine ⟨1, ?_⟩
    rintro a ⟨k, rfl⟩
    exact (hg k).2.trans (hle1 k)
  have hTsup : ∀ k, k < K → gapRatio P π k ≤ truncatedGap P π K := fun k hk =>
    le_csSup hbddT (Or.inr ⟨k, hk, rfl⟩)
  have hT0 : 0 ≤ truncatedGap P π K := le_csSup hbddT (Or.inl rfl)
  have hPsup : ∀ k, gapRatio P π k ≤ pseudoGap P π := fun k => le_csSup hbddP ⟨k, rfl⟩
  have hP0 : 0 ≤ pseudoGap P π := (hg 0).1.trans (hPsup 0)
  refine ⟨?_, ?_⟩
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro a (rfl | ⟨k, _, rfl⟩)
    · exact hP0
    · exact hPsup k
  · refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro a ⟨k, rfl⟩
    have hK : 0 ≤ 1 / ((K : ℝ) + 1) := by positivity
    by_cases hk : k < K
    · linarith [hTsup k hk]
    · have hkK : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        have : K ≤ k := not_lt.mp hk
        exact_mod_cast Nat.succ_le_succ this
      have : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hkK
      linarith [(hg k).2]
