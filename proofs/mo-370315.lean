import OMAStatements.S_mo_370315

theorem OMA.solution : type_of% @OMA.S_mo_370315.main := by
  intro R ι J _ _ _ _ h1 h2 h3
  refine ⟨fun f => ∑' i, f i, fun i g => ∑' j, g j, fun h => ∑' x, h x,
    fun f => (h1 f).hasSum, fun i g => (h3 i g).hasSum, fun h => (h2 h).hasSum, ?_⟩
  intro h
  have hs := (h2 h).hasSum
  have := hs.sigma (fun i => (h3 i (fun j => h ⟨i, j⟩)).hasSum)
  exact this.tsum_eq.symm
