import OMAStatements.S_mo_180697

theorem OMA.solution : type_of% @OMA.S_mo_180697.main := by
  intro p hp h4 A hA
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h4
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare hchar
  have hn0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, by simp⟩
  have hBcard : (A.image (fun a => n * a)).card = A.card :=
    Finset.card_image_of_injective _ (mul_right_injective₀ hn0)
  have hinj : Set.InjOn (fun ab : ZMod p × ZMod p => ab.1 - ab.2)
      ((A ×ˢ A.image (fun a => n * a) : Finset (ZMod p × ZMod p)) : Set (ZMod p × ZMod p)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_image] at hab hab'
    obtain ⟨ha, c, hc, rfl⟩ := hab
    obtain ⟨ha', c', hc', rfl⟩ := hab'
    simp only at heq
    by_cases haa : a = a'
    · subst haa
      have : n * c = n * c' := by linear_combination (-1 : ZMod p) * heq
      have := mul_left_cancel₀ hn0 this
      subst this; rfl
    · exfalso
      obtain ⟨s, hs⟩ := hA a ha a' ha' haa
      have hs0 : s ≠ 0 := by
        rintro rfl
        apply haa
        have : a - a' = 0 := by rw [hs]; ring
        exact sub_eq_zero.1 this
      have hcc : c ≠ c' := by
        rintro rfl
        apply haa
        have : a - a' = 0 := by linear_combination heq
        exact sub_eq_zero.1 this
      obtain ⟨t, ht⟩ := hA c hc c' hc' hcc
      have ht0 : t ≠ 0 := by
        rintro rfl
        apply hcc
        have : c - c' = 0 := by rw [ht]; ring
        exact sub_eq_zero.1 this
      apply hn
      refine ⟨s / t, ?_⟩
      have e1 : s * s = n * (t * t) := by
        linear_combination (-1 : ZMod p) * hs + heq + n * ht
      field_simp
      linear_combination (-1 : ZMod p) * e1
  have hle := Finset.card_le_card_of_injOn (fun ab : ZMod p × ZMod p => ab.1 - ab.2)
    (t := (Finset.univ : Finset (ZMod p))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_product, hBcard, Finset.card_univ, ZMod.card] at hle
  nlinarith [hle]
