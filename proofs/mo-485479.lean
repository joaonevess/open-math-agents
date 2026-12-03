import OMAStatements.S_mo_485479

namespace ZetaAux

theorem dec (d1 d2 e1 e2 ω : ℝ) (hn : d1 ^ 2 + d2 ^ 2 ≠ 0)
    (hc : d1 * e2 - d2 * e1 = ω * (d1 ^ 2 + d2 ^ 2)) :
    e1 = (d1 * e1 + d2 * e2) / (d1 ^ 2 + d2 ^ 2) * d1 + ω * (-d2) ∧
    e2 = (d1 * e1 + d2 * e2) / (d1 ^ 2 + d2 ^ 2) * d2 + ω * d1 := by
  constructor
  · field_simp
    linear_combination (-d2) * hc
  · field_simp
    linear_combination d1 * hc

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_485479.main := by
  intro V _ _ G _ p δp hconn hex hne
  have hnorm : ∀ v u, G.Adj v u → OMA.S_mo_485479.normSq (p u - p v) ≠ 0 := by
    intro v u h h0
    apply hne v u h
    unfold OMA.S_mo_485479.normSq at h0
    have h1 : (p u - p v).1 = 0 := by nlinarith [sq_nonneg (p u - p v).1, sq_nonneg (p u - p v).2]
    have h2 : (p u - p v).2 = 0 := by nlinarith [sq_nonneg (p u - p v).1, sq_nonneg (p u - p v).2]
    have h3 : p u - p v = 0 := Prod.ext h1 h2
    exact (sub_eq_zero.1 h3).symm
  have hsymm : ∀ v u, OMA.S_mo_485479.rot p δp v u = OMA.S_mo_485479.rot p δp u v := by
    intro v u
    simp only [OMA.S_mo_485479.rot, OMA.S_mo_485479.cross, OMA.S_mo_485479.normSq, Prod.fst_sub,
      Prod.snd_sub]
    ring
  have hrot : ∀ v u ω, G.Adj v u →
      (OMA.S_mo_485479.rot p δp v u = ω ↔
        OMA.S_mo_485479.cross (p u - p v) (δp u - δp v) = ω * OMA.S_mo_485479.normSq (p u - p v)) := by
    intro v u ω h
    unfold OMA.S_mo_485479.rot
    rw [div_eq_iff (hnorm v u h)]
  constructor
  · intro H
    obtain ⟨v0, u0, h0⟩ := hex
    set ω := OMA.S_mo_485479.rot p δp v0 u0 with hω
    have step : ∀ a b : V, G.Adj a b → (∀ u, G.Adj a u → OMA.S_mo_485479.rot p δp a u = ω) →
        (∀ u, G.Adj b u → OMA.S_mo_485479.rot p δp b u = ω) := by
      intro a b hab Pa u hbu
      rw [H b u a hbu hab.symm, hsymm b a]
      exact Pa b hab
    have walk : ∀ {a b : V} (W : G.Walk a b), (∀ u, G.Adj a u → OMA.S_mo_485479.rot p δp a u = ω) →
        (∀ u, G.Adj b u → OMA.S_mo_485479.rot p δp b u = ω) := by
      intro a b W
      induction W with
      | nil => exact id
      | cons h W ih => exact fun Pa => ih (step _ _ h Pa)
    have P0 : ∀ u, G.Adj v0 u → OMA.S_mo_485479.rot p δp v0 u = ω := fun u hu => H v0 u u0 hu h0
    have hall : ∀ v u, G.Adj v u → OMA.S_mo_485479.rot p δp v u = ω := by
      intro v u hvu
      obtain ⟨W⟩ := hconn.preconnected v0 v
      exact walk W P0 u hvu
    refine ⟨ω, fun v u => ((p u - p v).1 * (δp u - δp v).1 + (p u - p v).2 * (δp u - δp v).2) /
      OMA.S_mo_485479.normSq (p u - p v), ?_⟩
    intro v u h
    have hc := (hrot v u ω h).1 (hall v u h)
    have hn := hnorm v u h
    have hc' : (p u - p v).1 * (δp u - δp v).2 - (p u - p v).2 * (δp u - δp v).1 =
        ω * ((p u - p v).1 ^ 2 + (p u - p v).2 ^ 2) := hc
    have hn' : (p u - p v).1 ^ 2 + (p u - p v).2 ^ 2 ≠ 0 := hn
    obtain ⟨k1, k2⟩ := ZetaAux.dec _ _ _ _ _ hn' hc'
    exact Prod.ext k1 k2
  · rintro ⟨ω, α, h⟩
    have hall : ∀ v u, G.Adj v u → OMA.S_mo_485479.rot p δp v u = ω := by
      intro v u hvu
      rw [hrot v u ω hvu]
      have := h v u hvu
      rw [this]
      simp only [OMA.S_mo_485479.cross, OMA.S_mo_485479.normSq, OMA.S_mo_485479.J, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    intro v u w hu hw
    rw [hall v u hu, hall v w hw]
