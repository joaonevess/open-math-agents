import OMAStatements.S_mo_237817

namespace ZetaAux237817

open OMA.S_mo_237817

theorem shift_pow (R : Type) [Semiring R] (n k : ℕ) :
    (shift R n) ^ k = Matrix.of fun i j => if j.val = i.val + k then (1 : R) else 0 := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, shift, Matrix.of_apply]
    by_cases h : j.val = i.val + (k + 1)
    · rw [if_pos h]
      have hl : i.val + k < n := by have := j.2; omega
      rw [Finset.sum_eq_single (⟨i.val + k, hl⟩ : Fin n)]
      · simp; omega
      · intro l _ hl'
        have : l.val ≠ i.val + k := fun e => hl' (Fin.ext e)
        simp [this]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro l _
      by_cases h1 : l.val = i.val + k
      · have : ¬ (j.val = l.val + 1) := by omega
        rw [if_pos h1, if_neg this, mul_zero]
      · simp [h1]

theorem shift_pow_n (R : Type) [Semiring R] (n : ℕ) : (shift R n) ^ n = 0 := by
  rw [shift_pow]
  ext i j
  have := j.2
  simp only [Matrix.of_apply, Matrix.zero_apply]
  rw [if_neg]
  omega

theorem ad_eq (R : Type) [CommRing R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R) :
    ad e = ⇑(LinearMap.mulLeft R e - LinearMap.mulRight R e) := by
  funext X
  simp [ad]

theorem ad_iter (R : Type) [CommRing R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R) (k : ℕ)
    (X : Matrix (Fin n) (Fin n) R) :
    (ad e)^[k] X = ((LinearMap.mulLeft R e - LinearMap.mulRight R e) ^ k) X := by
  rw [Module.End.pow_apply, ad_eq R n e]

theorem ad_split (R : Type) [CommRing R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R) :
    LinearMap.mulLeft R e - LinearMap.mulRight R e =
      LinearMap.mulLeft R e + LinearMap.mulRight R (-e) := by
  ext; simp [sub_eq_add_neg]

theorem ad_pow_zero (R : Type) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (e : Matrix (Fin n) (Fin n) R)
    (he : e ^ n = 0) :
    (LinearMap.mulLeft R e - LinearMap.mulRight R e) ^ (2 * n - 1) = 0 := by
  have hc : Commute (LinearMap.mulLeft R e) (LinearMap.mulRight R (-e)) :=
    LinearMap.commute_mulLeft_right e (-e)
  have hL : (LinearMap.mulLeft R e) ^ n = 0 := by
    rw [LinearMap.pow_mulLeft, he]
    ext; simp
  have hR : (LinearMap.mulRight R (-e)) ^ n = 0 := by
    rw [LinearMap.pow_mulRight, neg_pow, he, mul_zero]
    ext; simp
  rw [ad_split]
  exact hc.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hL hR (by omega)

theorem ad_pow_p (n p : ℕ) [hp : Fact p.Prime] (hn1 : 1 ≤ n) (hnp : n ≤ p)
    (e : Matrix (Fin n) (Fin n) (ZMod p)) (he : e ^ n = 0) :
    (LinearMap.mulLeft (ZMod p) e - LinearMap.mulRight (ZMod p) e) ^ p = 0 := by
  have hch : CharP (Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p)) p :=
    Module.charP_end (R := ZMod p) (M := Matrix (Fin n) (Fin n) (ZMod p)) ⟨1, by
      rw [Ideal.torsionOf_eq_bot_iff_of_noZeroSMulDivisors]
      intro h
      have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this⟩
  rw [sub_pow_char_of_commute p (LinearMap.commute_mulLeft_right e e), LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight, pow_eq_zero_of_le hnp he]
  ext; simp

theorem ad_pow_ne (n : ℕ) (hn : 2 ≤ n) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 ∧ (ad (shift ℚ n))^[2 * n - 2] X ≠ 0 := by
  have h0 : 0 < n := by omega
  have h1 : n - 1 < n := by omega
  let a : Fin n := ⟨0, h0⟩
  let b : Fin n := ⟨n - 1, h1⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [a, b] at this
    omega
  have hE : (shift ℚ n) ^ (n - 1) = Matrix.single a b (1 : ℚ) := by
    rw [shift_pow]
    ext i j
    simp only [Matrix.of_apply, Matrix.single_apply, a, b, Fin.ext_iff]
    have := i.2
    have := j.2
    by_cases hh : j.val = i.val + (n - 1)
    · rw [if_pos hh, if_pos]
      omega
    · rw [if_neg hh, if_neg]
      omega
  refine ⟨Matrix.single b a (1 : ℚ), Matrix.trace_single_eq_of_ne b a 1 hab.symm, ?_⟩
  rw [ad_iter ℚ n]
  intro hX
  have hc : Commute (LinearMap.mulLeft ℚ (shift ℚ n)) (LinearMap.mulRight ℚ (-(shift ℚ n))) :=
    LinearMap.commute_mulLeft_right _ _
  have hnil : (shift ℚ n) ^ n = 0 := shift_pow_n ℚ n
  have hneg : (-(shift ℚ n)) ^ n = 0 := by rw [neg_pow, hnil, mul_zero]
  rw [ad_split, hc.add_pow, LinearMap.sum_apply, Finset.sum_eq_single (n - 1)] at hX
  · simp only [Module.End.mul_apply, Module.End.natCast_apply, LinearMap.pow_mulLeft,
      LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hX
    have hb : 2 * n - 2 - (n - 1) = n - 1 := by omega
    rw [hb, hE] at hX
    have hpos : 0 < (2 * n - 2).choose (n - 1) := Nat.choose_pos (by omega)
    rcases Nat.even_or_odd (n - 1) with h | h
    · rw [Even.neg_pow h, hE] at hX
      have := congrFun (congrFun hX a) b
      simp at this
      omega
    · rw [Odd.neg_pow h, hE] at hX
      have := congrFun (congrFun hX a) b
      simp at this
      omega
  · intro m hm hmn
    rw [Finset.mem_range] at hm
    by_cases hmn' : n ≤ m
    · have : (LinearMap.mulLeft ℚ (shift ℚ n)) ^ m = 0 := by
        rw [LinearMap.pow_mulLeft, pow_eq_zero_of_le hmn' hnil]
        ext; simp
      rw [this]; simp
    · have hmn'' : n ≤ 2 * n - 2 - m := by omega
      have : (LinearMap.mulRight ℚ (-(shift ℚ n))) ^ (2 * n - 2 - m) = 0 := by
        rw [LinearMap.pow_mulRight, pow_eq_zero_of_le hmn'' hneg]
        ext; simp
      rw [this]; simp
  · intro hh
    exfalso
    apply hh
    rw [Finset.mem_range]
    omega

end ZetaAux237817

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  refine ⟨fun n hn => ⟨fun X _ => ?_, ?_⟩, ?_⟩
  · rw [ZetaAux237817.ad_iter ℚ n, ZetaAux237817.ad_pow_zero ℚ n (by omega) _
      (ZetaAux237817.shift_pow_n ℚ n)]
    rfl
  · exact ZetaAux237817.ad_pow_ne n hn
  · intro n p hn hp hnp X _
    have : Fact p.Prime := ⟨hp⟩
    rw [ZetaAux237817.ad_iter (ZMod p) n, ZetaAux237817.ad_pow_p n p (by omega) hnp _
      (ZetaAux237817.shift_pow_n (ZMod p) n)]
    rfl
