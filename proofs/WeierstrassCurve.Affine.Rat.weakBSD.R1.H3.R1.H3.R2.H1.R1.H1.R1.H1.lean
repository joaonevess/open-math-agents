import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro K _ _
  haveI : Group.FG (NumberField.RingOfIntegers K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  haveI := Subgroup.finiteIndex_range_powMonoidHom_of_fg (NumberField.RingOfIntegers K)ˣ
    (n := 2) two_ne_zero
  infer_instance
