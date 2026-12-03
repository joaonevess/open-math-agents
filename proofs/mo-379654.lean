import OMAStatements.S_mo_379654

namespace ZetaAux

open OMA.S_mo_379654

theorem spanning {V : Type} {G T : SimpleGraph V} {S : Set V} (hG : G.Connected) (hle : T ≤ G)
    (hS : IsTreeOn T S) : ∃ T', T ≤ T' ∧ T' ≤ G ∧ IsTreeOn T' Set.univ := by
  obtain ⟨F, h1, h2, hF⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hle hS.2.1
  exact ⟨F, h1, h2, ⟨hS.1.some, trivial⟩, hF.IsAcyclic, fun _ _ _ => ⟨trivial, trivial⟩,
    fun u _ v _ => hF.isConnected.preconnected u v⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_379654.main := by
  intro V _ G hG hne
  obtain ⟨m, T₁, T₂, T₃, S₁, S₂, S₃, h1, h2, h3, hcov, hT1, hT2, hT3, rfl⟩ := hne
  obtain ⟨F1, a1, b1, c1⟩ := ZetaAux.spanning hG h1 hT1
  obtain ⟨F2, a2, b2, c2⟩ := ZetaAux.spanning hG h2 hT2
  obtain ⟨F3, a3, b3, c3⟩ := ZetaAux.spanning hG h3 hT3
  constructor
  · refine ⟨F1, F2, F3, Set.univ, Set.univ, Set.univ, b1, b2, b3,
      hcov.trans (sup_le_sup (sup_le_sup a1 a2) a3), c1, c2, c3, ?_⟩
    rw [Set.ncard_univ]
    ring
  · intro m hm
    obtain ⟨U₁, U₂, U₃, R₁, R₂, R₃, -, -, -, -, -, -, -, rfl⟩ := hm
    have e1 := Set.ncard_le_ncard (Set.subset_univ R₁) (Set.toFinite _)
    have e2 := Set.ncard_le_ncard (Set.subset_univ R₂) (Set.toFinite _)
    have e3 := Set.ncard_le_ncard (Set.subset_univ R₃) (Set.toFinite _)
    rw [Set.ncard_univ] at e1 e2 e3
    omega
