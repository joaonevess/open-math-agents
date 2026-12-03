import OMAStatements.S_mo_484365
import Mathlib
namespace ZetaAux484365

theorem key : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (n : ℕ),
    let m := IsLocalRing.maximalIdeal R
    m ^ (n + 1) = ⊥ →
      ((⊥ : Ideal R).colon (m : Set R) = m ^ n ↔
        ∀ I : Ideal R, IsAtom I → I ≤ m ^ n) := by
  intro R _ _ _ n m hm
  have hsoc : m ^ n ≤ (⊥ : Ideal R).colon (m : Set R) := by
    intro x hx
    rw [Submodule.mem_colon]
    intro s hs
    have h1 : s * x ∈ m ^ (n+1) := by
      rw [pow_succ']; exact Ideal.mul_mem_mul hs hx
    rw [hm] at h1
    simp only [smul_eq_mul, Ideal.mem_bot] at h1 ⊢
    rw [mul_comm]; exact h1
  constructor
  · intro h I hI
    rw [← h]
    have hle : m * I ≤ I := Ideal.mul_le_right
    rcases (hI.le_iff).1 hle with h0 | h0
    · intro x hx
      rw [Submodule.mem_colon]
      intro s hs
      have h1 : s * x ∈ m * I := Ideal.mul_mem_mul hs hx
      rw [h0] at h1
      simp only [smul_eq_mul, Ideal.mem_bot] at h1 ⊢
      rw [mul_comm]; exact h1
    · exfalso
      have hpow : ∀ k : ℕ, m ^ k * I = I := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_assoc, h0, ih]
      have := hpow (n+1)
      rw [hm] at this
      simp at this
      exact hI.1 this.symm
  · intro h
    apply le_antisymm _ hsoc
    intro x hx
    rw [Submodule.mem_colon] at hx
    by_cases hx0 : x = 0
    · subst hx0; exact Submodule.zero_mem _
    have hatom : IsAtom (Ideal.span {x}) := by
      refine ⟨?_, ?_⟩
      · rw [Ne, Ideal.span_singleton_eq_bot]; exact hx0
      · intro J hJ
        by_contra hJ0
        obtain ⟨z, hzJ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
        have hzs : z ∈ Ideal.span {x} := hJ.le hzJ
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hzs
        have hrm : r ∉ m := by
          intro hrm
          have := hx r hrm
          simp only [smul_eq_mul, Ideal.mem_bot] at this
          exact hz0 (by rw [← hr, mul_comm]; exact this)
        have hu : IsUnit r := by
          by_contra hnu
          exact hrm ((IsLocalRing.mem_maximalIdeal r).2 hnu)
        obtain ⟨u, rfl⟩ := hu
        have hxJ : x ∈ J := by
          have : x = ((u⁻¹ : Rˣ) : R) * z := by
            rw [← hr, ← mul_assoc, Units.inv_mul, one_mul]
          rw [this]
          exact J.mul_mem_left _ hzJ
        have : Ideal.span {x} ≤ J := (Ideal.span_singleton_le_iff_mem J).2 hxJ
        exact absurd hJ (not_lt_of_ge this)
    exact h _ hatom (Ideal.subset_span rfl)
end ZetaAux484365

theorem OMA.solution : type_of% @OMA.S_mo_484365.main := ZetaAux484365.key
