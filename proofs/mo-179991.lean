import OMAStatements.S_mo_179991

namespace ZetaAux
open OMA.S_mo_179991

lemma part1 (q : ℝ) (hq : q ≠ 1) (p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    qInformation q (p * r) =
      qInformation q p + qInformation q r + (1 - q) * qInformation q p * qInformation q r := by
  have h1 : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  unfold qInformation
  rw [Real.mul_rpow hp.le hr.le]
  field_simp
  ring

lemma part2 (q : ℝ) (hq : q ≠ 1) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    tsallis q x = x * qInformation q x + (1 - x) * qInformation q (1 - x) := by
  have h1 : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hy : 0 < 1 - x := by linarith
  unfold tsallis powerSum qInformation
  rw [Real.rpow_sub_one hx0.ne', Real.rpow_sub_one hy.ne']
  field_simp
  ring

lemma key (q x y : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    (1 - x) ^ q * powerSum q (y / (1 - x)) = y ^ q + (1 - x - y) ^ q := by
  have ha : 0 < 1 - x := by linarith
  have hz : 0 ≤ y / (1 - x) := div_nonneg hy ha.le
  have hz1 : 0 ≤ 1 - y / (1 - x) := by
    rw [sub_nonneg, div_le_one ha]; linarith
  unfold powerSum
  rw [mul_add, ← Real.mul_rpow ha.le hz, ← Real.mul_rpow ha.le hz1]
  have e1 : (1 - x) * (y / (1 - x)) = y := by field_simp
  have e2 : (1 - x) * (1 - y / (1 - x)) = 1 - x - y := by field_simp
  rw [e1, e2]

lemma ps_pos (q z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 < powerSum q z := by
  unfold powerSum
  rcases hz.eq_or_lt with h | h
  · subst h
    have := Real.rpow_nonneg (le_refl (0 : ℝ)) q
    simp only [sub_zero]
    linarith [Real.one_rpow q]
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h q)
      (Real.rpow_nonneg (by linarith) q)

lemma exp_renyi (q z : ℝ) (hq : q ≠ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp ((1 - q) * renyi q z) = powerSum q z := by
  have h1 : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  unfold renyi
  have : (1 - q) * (Real.log (powerSum q z) / (1 - q)) = Real.log (powerSum q z) := by
    field_simp
  rw [this, Real.exp_log (ps_pos q z hz hz1)]

lemma tsallis_grp (q x y : ℝ) (hq : q ≠ 1) (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) :
    tsallis q x + (1 - x) ^ q * tsallis q (y / (1 - x)) =
      (x ^ q + y ^ q + (1 - x - y) ^ q - 1) / (1 - q) := by
  have h := key q x y hx hx1 hy hxy
  unfold tsallis
  have e : (1 - x) ^ q * ((powerSum q (y / (1 - x)) - 1) / (1 - q)) =
      ((1 - x) ^ q * powerSum q (y / (1 - x)) - (1 - x) ^ q) / (1 - q) := by ring
  rw [e, h]
  unfold powerSum
  ring

lemma renyi_grp (q x y : ℝ) (hq : q ≠ 1) (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) :
    Real.exp ((1 - q) * renyi q x) +
        (1 - x) ^ q * (Real.exp ((1 - q) * renyi q (y / (1 - x))) - 1) =
      x ^ q + y ^ q + (1 - x - y) ^ q := by
  have ha : 0 < 1 - x := by linarith
  have hz : 0 ≤ y / (1 - x) := div_nonneg hy ha.le
  have hz1 : y / (1 - x) ≤ 1 := by
    rw [div_le_one ha]; linarith
  rw [exp_renyi q x hq hx hx1.le, exp_renyi q _ hq hz hz1]
  have h := key q x y hx hx1 hy hxy
  have e : (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
      (1 - x) ^ q * powerSum q (y / (1 - x)) - (1 - x) ^ q := by ring
  rw [e, h]
  unfold powerSum
  ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  refine ⟨fun p r hp hr => ZetaAux.part1 q hq p r hp hr,
    fun x hx0 hx1 => ZetaAux.part2 q hq x hx0 hx1, ?_⟩
  intro x y hx hx1 hy hy1 hxy _
  constructor
  · rw [ZetaAux.tsallis_grp q x y hq hx hx1 hy hxy,
      ZetaAux.tsallis_grp q y x hq hy hy1 hx (by linarith)]
    rw [show 1 - y - x = 1 - x - y by ring]
    ring
  · rw [ZetaAux.renyi_grp q x y hq hx hx1 hy hxy,
      ZetaAux.renyi_grp q y x hq hy hy1 hx (by linarith)]
    rw [show 1 - y - x = 1 - x - y by ring]
    ring
