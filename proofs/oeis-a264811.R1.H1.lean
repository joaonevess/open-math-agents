import OMAReductions.R_oeis_a264811_R1

open OMA.S_oeis_a264811

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a264811_R1.H1 := by
  intro n hn0 hn
  interval_cases n
  · exact ⟨6, 12, by norm_num, by norm_num, by decide⟩
  · exact ⟨7, 13, by norm_num, by norm_num, by decide⟩
  · exact ⟨1, 7, by norm_num, by norm_num, by decide⟩
  · exact ⟨8, 14, by norm_num, by norm_num, by decide⟩
  · exact ⟨8, 14, by norm_num, by norm_num, by decide⟩
  · exact ⟨2, 8, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨9, 15, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨9, 15, by norm_num, by norm_num, by decide⟩
  · exact ⟨22, 28, by norm_num, by norm_num, by decide⟩
  · exact ⟨3, 9, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨8, 14, by norm_num, by norm_num, by decide⟩
  · exact ⟨10, 16, by norm_num, by norm_num, by decide⟩
  · exact ⟨22, 28, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨34, 40, by norm_num, by norm_num, by decide⟩
  · exact ⟨10, 16, by norm_num, by norm_num, by decide⟩
  · exact ⟨10, 16, by norm_num, by norm_num, by decide⟩
  · exact ⟨23, 29, by norm_num, by norm_num, by decide⟩
  · exact ⟨29, 35, by norm_num, by norm_num, by decide⟩
  · exact ⟨4, 10, by norm_num, by norm_num, by decide⟩
  · exact ⟨10, 16, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨41, 47, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨3, 9, by norm_num, by norm_num, by decide⟩
  · exact ⟨9, 15, by norm_num, by norm_num, by decide⟩
  · exact ⟨53, 59, by norm_num, by norm_num, by decide⟩
  · exact ⟨11, 17, by norm_num, by norm_num, by decide⟩
  · exact ⟨17, 23, by norm_num, by norm_num, by decide⟩
  · exact ⟨23, 29, by norm_num, by norm_num, by decide⟩
  · exact ⟨23, 29, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨3, 9, by norm_num, by norm_num, by decide⟩
  · exact ⟨35, 41, by norm_num, by norm_num, by decide⟩
  · exact ⟨9, 15, by norm_num, by norm_num, by decide⟩
  · exact ⟨11, 17, by norm_num, by norm_num, by decide⟩
  · exact ⟨15, 21, by norm_num, by norm_num, by decide⟩
  · exact ⟨11, 17, by norm_num, by norm_num, by decide⟩
  · exact ⟨18, 24, by norm_num, by norm_num, by decide⟩
  · exact ⟨24, 30, by norm_num, by norm_num, by decide⟩
  · exact ⟨24, 30, by norm_num, by norm_num, by decide⟩
  · exact ⟨30, 36, by norm_num, by norm_num, by decide⟩
  · exact ⟨23, 29, by norm_num, by norm_num, by decide⟩
  · exact ⟨5, 11, by norm_num, by norm_num, by decide⟩
  · exact ⟨36, 42, by norm_num, by norm_num, by decide⟩
  · exact ⟨11, 17, by norm_num, by norm_num, by decide⟩
  · exact ⟨59, 65, by norm_num, by norm_num, by decide⟩
  · exact ⟨1, 7, by norm_num, by norm_num, by decide⟩
  · exact ⟨3, 9, by norm_num, by norm_num, by decide⟩
  · exact ⟨42, 48, by norm_num, by norm_num, by decide⟩
  · exact ⟨7, 13, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, 6, by norm_num, by norm_num, by decide⟩
  · exact ⟨48, 54, by norm_num, by norm_num, by decide⟩
  · exact ⟨4, 10, by norm_num, by norm_num, by decide⟩
  · exact ⟨48, 54, by norm_num, by norm_num, by decide⟩
  · exact ⟨10, 16, by norm_num, by norm_num, by decide⟩
