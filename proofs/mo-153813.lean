import OMAStatements.S_mo_153813

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_153813.main := by
  intro n f hf hP c q hc hct hq A hA hqA
  set P := volume.withDensity f with hPdef
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x | c ≤ f x} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const hf
  have h1 : P S ≤ P A := hq ▸ hqA
  have hPS : P S = P (S ∩ A) + P (S \ A) := (measure_inter_add_sdiff S hA).symm
  have hPA : P A = P (S ∩ A) + P (A \ S) := by
    rw [Set.inter_comm]; exact (measure_inter_add_sdiff A hSm).symm
  have hfin : P (S ∩ A) ≠ ⊤ := measure_ne_top P _
  have h2 : P (S \ A) ≤ P (A \ S) := by
    rw [hPS, hPA] at h1
    exact (ENNReal.add_le_add_iff_left hfin).mp h1
  have h3 : c * volume (S \ A) ≤ P (S \ A) := by
    rw [hPdef, withDensity_apply _ (hSm.diff hA)]
    calc c * volume (S \ A) = ∫⁻ x in S \ A, c ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S \ A, f x ∂volume := setLIntegral_mono hf (fun x hx => hx.1)
  have h4 : P (A \ S) ≤ c * volume (A \ S) := by
    rw [hPdef, withDensity_apply _ (hA.diff hSm)]
    calc ∫⁻ x in A \ S, f x ∂volume ≤ ∫⁻ x in A \ S, c ∂volume :=
          setLIntegral_mono measurable_const (fun x hx => le_of_lt (not_le.mp hx.2))
      _ = c * volume (A \ S) := by rw [setLIntegral_const]
  have h5 : volume (S \ A) ≤ volume (A \ S) := by
    have : c * volume (S \ A) ≤ c * volume (A \ S) := h3.trans (h2.trans h4)
    exact (ENNReal.mul_le_mul_iff_right hc.ne' hct).mp this
  calc volume S = volume (S ∩ A) + volume (S \ A) := (measure_inter_add_sdiff S hA).symm
    _ ≤ volume (S ∩ A) + volume (A \ S) := by gcongr
    _ = volume A := by rw [Set.inter_comm]; exact measure_inter_add_sdiff A hSm
