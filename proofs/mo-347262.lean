import OMAStatements.S_mo_347262

namespace ZetaAux347262
open OMA.S_mo_347262

lemma bal_zero (M : ℕ) (u : Triple) (hu : Balanced M u) (h : u.2.2 = 0) : u = 0 := by
  obtain ⟨a, b, c⟩ := u
  simp only [OMA.S_mo_347262.Balanced] at hu h
  subst h
  simp at hu
  simp [hu.1, hu.2]

lemma atom_third (M : ℕ) (x : Triple) (hx : Atom M x) : x.2.2 = 1 := by
  obtain ⟨hb, hne, hat⟩ := hx
  obtain ⟨a, b, c⟩ := x
  simp only [OMA.S_mo_347262.Balanced] at hb
  rcases Nat.lt_trichotomy c 1 with hc | hc | hc
  · exfalso
    have hc0 : c = 0 := by omega
    subst hc0
    apply hne
    simp at hb
    simp [hb.1, hb.2]
  · exact hc
  · exfalso
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hmul : M * (c' + 1) = M * c' + M := by ring
    have hc1 : 1 ≤ c' := by omega
    have hMc : M * 1 ≤ M * c' := Nat.mul_le_mul_left M hc1
    have key := hat (min a M, M - min a M, 1) (a - min a M, b - (M - min a M), c')
      (by simp [OMA.S_mo_347262.Balanced]) (by simp [OMA.S_mo_347262.Balanced]; omega)
      (by
        simp only [Prod.mk_add_mk, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩ <;> omega)
    rcases key with h | h
    · simp at h
    · simp at h; omega

theorem sol : ∀ M : ℕ,
    (∀ x : Triple, Atom M x ↔ x ∈ generators M) ∧
    (generators M).card = M+1 := by
  intro M
  refine ⟨fun x => ?_, ?_⟩
  · constructor
    · intro hx
      have h3 := atom_third M x hx
      obtain ⟨a, b, c⟩ := x
      simp only at h3
      subst h3
      have hb := hx.1
      simp only [OMA.S_mo_347262.Balanced] at hb
      simp only [generators, Finset.mem_image, Finset.mem_range]
      refine ⟨a, by omega, ?_⟩
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · intro hx
      simp only [generators, Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨by simp [OMA.S_mo_347262.Balanced]; omega, by simp, ?_⟩
      intro u v hu hv huv
      obtain ⟨u1, u2, u3⟩ := u
      obtain ⟨v1, v2, v3⟩ := v
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at huv
      have : u3 = 0 ∨ v3 = 0 := by omega
      rcases this with h | h
      · left; exact bal_zero M _ hu h
      · right; exact bal_zero M _ hv h
  · unfold generators
    rw [Finset.card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h)]
    simp

end ZetaAux347262

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := ZetaAux347262.sol
