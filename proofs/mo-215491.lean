import OMAStatements.S_mo_215491

namespace ZetaAux215

open OMA.S_mo_215491

theorem rpow_mem {u n : ℝ} (hn : 0 < n) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hu0 n, Real.rpow_le_one hu0 hu1 hn.le⟩

theorem part1 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    A1 p x ∈ Set.Icc (0 : ℝ) 1 ∧ A1 p (A1 p x) = x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hD : 0 < 1 - (1 - p) * x := by nlinarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold A1; exact div_nonneg (by linarith) hD.le
  · unfold A1; rw [div_le_one hD]; nlinarith
  · unfold A1
    have hy : 1 - (1 - x) / (1 - (1 - p) * x) = p * x / (1 - (1 - p) * x) := by
      rw [one_sub_div hD.ne']; congr 1; ring
    have hD' : 1 - (1 - p) * ((1 - x) / (1 - (1 - p) * x)) = p / (1 - (1 - p) * x) := by
      rw [← mul_div_assoc, one_sub_div hD.ne']; congr 1; ring
    rw [hy, hD']
    generalize 1 - (1 - p) * x = D at hD ⊢
    field_simp

theorem part2 (n : ℝ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    A2 n x ∈ Set.Icc (0 : ℝ) 1 ∧ A2 n (A2 n x) = x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hn' : n ≠ 0 := hn.ne'
  have hv := rpow_mem (u := 1 - x) (n := 1 / n) (by positivity) (by linarith) (by linarith)
  have hw := rpow_mem (u := 1 - (1 - x) ^ (1 / n)) (n := n) hn (by linarith [hv.2]) (by linarith [hv.1])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold A2; linarith [hw.2]
  · unfold A2; linarith [hw.1]
  · unfold A2
    have hv' : (1 - x) ^ n⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by simpa [one_div] using hv
    have e1 : 1 - (1 - (1 - (1 - x) ^ (1 / n)) ^ n) = (1 - (1 - x) ^ (1 / n)) ^ n := by ring
    rw [e1, one_div, Real.rpow_rpow_inv (by linarith [hv'.2]) hn']
    have e2 : 1 - (1 - (1 - x) ^ n⁻¹) = (1 - x) ^ n⁻¹ := by ring
    rw [e2, Real.rpow_inv_rpow (by linarith) hn']
    ring

theorem part3 (n : ℝ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    A3 n x ∈ Set.Icc (0 : ℝ) 1 ∧ A3 n (A3 n x) = x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hn' : n ≠ 0 := hn.ne'
  have hs := rpow_mem (u := x) (n := n) hn hx0 hx1
  have hv := rpow_mem (u := 1 - x ^ n) (n := 1 / n) (by positivity) (by linarith [hs.2]) (by linarith [hs.1])
  refine ⟨hv, ?_⟩
  unfold A3
  rw [one_div, Real.rpow_inv_rpow (by linarith [hs.2]) hn']
  have e : 1 - (1 - x ^ n) = x ^ n := by ring
  rw [e, Real.rpow_rpow_inv hx0 hn']

end ZetaAux215

theorem OMA.solution : type_of% @OMA.S_mo_215491.main := by
  refine ⟨fun p hp0 hp1 x hx => ZetaAux215.part1 p hp0 hp1 x hx,
    fun n hn x hx => ZetaAux215.part2 n hn x hx,
    fun n hn x hx => ZetaAux215.part3 n hn x hx⟩
