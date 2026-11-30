import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  intro n
  have := log_add_one_le_harmonic n
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  push_cast at this
  simpa [one_div] using this
