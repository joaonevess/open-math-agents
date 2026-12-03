import OMAStatements.S_mo_404172

open OMA.S_mo_404172
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b hk hl hq hbq hh hkl k' l' S
  have hg : 0 < k.gcd l := Nat.gcd_pos_of_pos_left _ hk
  have hk' : 0 < k' := Nat.div_pos (Nat.gcd_le_left _ hk) hg
  have hprim : IsPrimitiveRoot (root k') k' := Complex.isPrimitiveRoot_exp k' hk'.ne'
  have hmin : cyclotomic k' ℚ = minpoly ℚ (root k') := cyclotomic_eq_minpoly_rat hprim hk'
  have hroot : aeval (root k') (cyclotomic k' ℚ) = 0 := by
    rw [hmin]; exact minpoly.aeval ℚ _
  have hmod : ∀ P : ℚ[X], aeval (root k') (P %ₘ cyclotomic k' ℚ) = aeval (root k') P := by
    intro P
    have := modByMonic_add_div P (cyclotomic k' ℚ)
    calc aeval (root k') (P %ₘ cyclotomic k' ℚ)
        = aeval (root k') (P %ₘ cyclotomic k' ℚ + cyclotomic k' ℚ * (P /ₘ cyclotomic k' ℚ)) := by
          rw [map_add, map_mul, hroot]; simp
      _ = aeval (root k') P := by rw [this]
  have hS : S = aeval (root k') (phasePolynomial h l' k' q b) := by
    simp only [S, phasePolynomial, map_sum, map_pow, aeval_X, root]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hS' : S = aeval (root k') (phaseRemainder h l' k' q b) := by
    rw [hS, phaseRemainder, hmod]
  refine ⟨hS', ?_⟩
  constructor
  · intro hne hR
    apply hne
    rw [hS', hR]; simp
  · intro hR hS0
    apply hR
    by_contra hne
    have h0 : aeval (root k') (phaseRemainder h l' k' q b) = 0 := by rw [← hS']; exact hS0
    have h1 := minpoly.degree_le_of_ne_zero ℚ (root k') hne h0
    have h2 : (phaseRemainder h l' k' q b).degree < (cyclotomic k' ℚ).degree :=
      degree_modByMonic_lt _ (cyclotomic.monic k' ℚ)
    rw [← hmin] at h1
    exact absurd h2 (not_lt.2 h1)
