import OMAReductions.R_Erdos719_erdos_719_R1_H2_R1

namespace A8E719

open Finset

theorem pairing {α : Type*} [DecidableEq α] (m : ℕ) : ∀ U : Finset α, U.card = m → 2 ≤ m →
    ∃ P : Finset (Finset α), (∀ p ∈ P, p ⊆ U ∧ p.card = 2) ∧
      (∀ x ∈ U, ∃ p ∈ P, x ∈ p) ∧ 2 * P.card ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro U hU hm
  obtain ⟨a, ha⟩ : U.Nonempty := by rw [← Finset.card_pos]; omega
  have h1 : (U.erase a).card = m - 1 := by rw [Finset.card_erase_of_mem ha, hU]
  obtain ⟨b, hb⟩ : (U.erase a).Nonempty := by rw [← Finset.card_pos]; omega
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have hbU : b ∈ U := Finset.mem_of_mem_erase hb
  have hpair : ({a, b} : Finset α).card = 2 := Finset.card_pair_eq_two_iff.mpr (Ne.symm hba)
  have hpU : ({a, b} : Finset α) ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.mp hx]; exact hbU
  by_cases hm2 : m = 2
  · refine ⟨{U}, ?_, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact ⟨subset_refl _, by omega⟩
    · intro x hx
      exact ⟨U, Finset.mem_singleton_self _, hx⟩
    · simp; omega
  by_cases hm3 : m = 3
  · refine ⟨{U.erase a, {a, b}}, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨Finset.erase_subset _ _, by omega⟩
      · rw [Finset.mem_singleton.mp hp]; exact ⟨hpU, hpair⟩
    · intro x hx
      by_cases hxa : x = a
      · exact ⟨{a, b}, by simp, by simp [hxa]⟩
      · exact ⟨U.erase a, by simp, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
    · have := Finset.card_le_two (a := U.erase a) (b := ({a, b} : Finset α))
      omega
  have hU' : ((U.erase a).erase b).card = m - 2 := by
    rw [Finset.card_erase_of_mem hb, h1]; omega
  obtain ⟨P', hP'1, hP'2, hP'3⟩ := ih (m - 2) (by omega) ((U.erase a).erase b) hU' (by omega)
  refine ⟨insert {a, b} P', ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hpU, hpair⟩
    · exact ⟨(hP'1 p hp).1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
        (hP'1 p hp).2⟩
  · intro x hx
    by_cases hxa : x = a
    · exact ⟨{a, b}, Finset.mem_insert_self _ _, by simp [hxa]⟩
    by_cases hxb : x = b
    · exact ⟨{a, b}, Finset.mem_insert_self _ _, by simp [hxb]⟩
    obtain ⟨p, hp, hxp⟩ := hP'2 x (by simp [hxa, hxb, hx])
    exact ⟨p, Finset.mem_insert_of_mem hp, hxp⟩
  · have := Finset.card_insert_le ({a, b} : Finset α) P'
    omega

end A8E719

open Finset in
theorem OMA.solution : OMA.R_Erdos719_erdos_719_R1_H2_R1.H1 := by
  intro n r hr F hu hint
  classical
  by_cases hF : F = ∅
  · exact ⟨∅, by simp [hF], by simp⟩
  by_cases hstar : ∃ I : Finset (Fin n), I.card = r ∧ ∀ S ∈ F, I ⊆ S
  · obtain ⟨I, hI, hIS⟩ := hstar
    refine ⟨{I}, fun S hS => ⟨I, Finset.mem_singleton_self _,
      Finset.mem_powersetCard.mpr ⟨hIS S hS, hI⟩⟩, ?_⟩
    simp only [Finset.card_singleton]; omega
  push Not at hstar
  obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  have hAc : A.card = r + 1 := hu A hA
  obtain ⟨a, ha⟩ : A.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨B, hB, hAB⟩ := hstar (A.erase a) (by rw [Finset.card_erase_of_mem ha, hAc]; simp)
  have hBc : B.card = r + 1 := hu B hB
  have hIc : (A ∩ B).card = r := by
    have h1 := hint A hA B hB
    have h2 : (A ∩ B).card ≠ r + 1 := by
      intro h
      apply hAB
      have hIA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      intro x hx
      have hxA := Finset.mem_of_mem_erase hx
      rw [← hIA] at hxA
      exact (Finset.mem_inter.mp hxA).2
    have h3 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨T, hT, hIT⟩ := hstar (A ∩ B) hIc
  have hUc : (A ∪ B).card = r + 2 := by
    have := Finset.card_union_add_card_inter A B
    omega
  have key : ∀ S ∈ F, ∀ s ∈ S, s ∉ A ∪ B → S.erase s = A ∩ B := by
    intro S hS s hs hsU
    have hSc : S.card = r + 1 := hu S hS
    have hEc : (S.erase s).card = r := by rw [Finset.card_erase_of_mem hs, hSc]; simp
    have hsA : s ∉ A := fun h => hsU (Finset.mem_union_left _ h)
    have hsB : s ∉ B := fun h => hsU (Finset.mem_union_right _ h)
    have eA : S ∩ A = S.erase s := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_inter] at hx
        exact Finset.mem_erase.mpr ⟨fun h => hsA (by rw [← h]; exact hx.2), hx.1⟩
      · have := hint S hS A hA; omega
    have eB : S ∩ B = S.erase s := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_inter] at hx
        exact Finset.mem_erase.mpr ⟨fun h => hsB (by rw [← h]; exact hx.2), hx.1⟩
      · have := hint S hS B hB; omega
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hxA : x ∈ S ∩ A := by rw [eA]; exact hx
      have hxB : x ∈ S ∩ B := by rw [eB]; exact hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxA).2, (Finset.mem_inter.mp hxB).2⟩
    · omega
  have hTU : T ⊆ A ∪ B := by
    intro t ht
    by_contra htU
    have := key T hT t ht htU
    apply hIT
    rw [← this]
    exact Finset.erase_subset _ _
  have hall : ∀ S ∈ F, S ⊆ A ∪ B := by
    intro S hS s hs
    by_contra hsU
    have hE := key S hS s hs hsU
    have hsub : S ∩ T ⊆ (A ∩ B) ∩ T := by
      intro x hx
      rw [Finset.mem_inter] at hx ⊢
      refine ⟨?_, hx.2⟩
      rw [← hE]
      exact Finset.mem_erase.mpr ⟨fun h => hsU (by rw [← h]; exact hTU hx.2), hx.1⟩
    have hlt : ((A ∩ B) ∩ T).card < (A ∩ B).card :=
      Finset.card_lt_card ⟨Finset.inter_subset_left,
        fun h => hIT (fun x hx => (Finset.mem_inter.mp (h hx)).2)⟩
    have := Finset.card_le_card hsub
    have := hint S hS T hT
    omega
  obtain ⟨P, hP1, hP2, hP3⟩ := A8E719.pairing (r + 2) (A ∪ B) hUc (by omega)
  refine ⟨P.image (fun p => (A ∪ B) \ p), ?_, ?_⟩
  · intro S hS
    have hSU := hall S hS
    have hSc : S.card = r + 1 := hu S hS
    obtain ⟨x, hxU, hxS⟩ : ∃ x ∈ A ∪ B, x ∉ S := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (show A ∪ B ⊆ S from h)
      omega
    obtain ⟨p, hp, hxp⟩ := hP2 x hxU
    refine ⟨(A ∪ B) \ p, Finset.mem_image_of_mem _ hp, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · have hSeq : S = (A ∪ B).erase x :=
        Finset.eq_of_subset_of_card_le
          (fun y hy => Finset.mem_erase.mpr ⟨fun h => hxS (by rw [← h]; exact hy), hSU hy⟩)
          (by rw [Finset.card_erase_of_mem hxU]; omega)
      intro y hy
      rw [Finset.mem_sdiff] at hy
      rw [hSeq]
      exact Finset.mem_erase.mpr ⟨fun h => hy.2 (by rw [h]; exact hxp), hy.1⟩
    · rw [Finset.card_sdiff_of_subset (hP1 p hp).1, hUc, (hP1 p hp).2]
      omega
  · have := Finset.card_image_le (s := P) (f := fun p => (A ∪ B) \ p)
    omega
