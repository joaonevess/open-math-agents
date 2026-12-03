import OMAStatements.S_mo_346450

namespace ZetaAux
open OMA.S_mo_346450

lemma leastSize_mono {p q : ℕ → Prop} (h : ∀ n, p n → q n) : leastSize q ≤ leastSize p := by
  unfold leastSize
  apply sInf_le_sInf
  rintro k ⟨n, rfl, hn⟩
  exact ⟨n, rfl, h n hn⟩

lemma xx_of_rg (n : ℕ) (h : propertyRG n) : propertyXX n := by
  intro G
  rcases h G with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))

lemma rg_of_yy (n : ℕ) (h : propertyYY n) : propertyRG n := by
  intro G
  rcases h G with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_346450.main := by
  exact ⟨ZetaAux.leastSize_mono ZetaAux.xx_of_rg, ZetaAux.leastSize_mono ZetaAux.rg_of_yy⟩
