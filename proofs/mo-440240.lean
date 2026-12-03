import OMAStatements.S_mo_440240

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hf2 hg hg2
  have e1 : deriv g x = g1 := hg.deriv
  have e2 : deriv f x = f1 := hf.deriv
  have := (hf.mul hg2).sub (hg.mul hf2)
  exact this.congr_deriv (by rw [e1, e2]; ring)
