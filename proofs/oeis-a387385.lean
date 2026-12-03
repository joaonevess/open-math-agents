import OMAStatements.S_oeis_a387385

open OMA.S_oeis_a387385

theorem OMA.solution : type_of% @OMA.S_oeis_a387385.main := by
  intro hconj parts _ hadm
  have h0 : 0 ∈ offsets parts := by cases parts <;> simp [offsets]
  have hinf := hconj _ hadm
  obtain ⟨t, ht⟩ := hinf.nonempty
  have ht' : ∀ h ∈ offsets parts, (t + h).Prime := fun h hh => ht h hh
  have hne : (starts parts).Nonempty := ⟨t, by simpa using ht' 0 h0, ht'⟩
  have hmem : entry parts ∈ starts parts := Nat.sInf_mem hne
  exact ⟨⟨hmem, fun q hq => Nat.sInf_le hq⟩, hmem.1⟩
