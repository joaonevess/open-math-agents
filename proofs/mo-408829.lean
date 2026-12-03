import OMAStatements.S_mo_408829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408829.main := by
  intro V _ k D H hk hD
  have hN : 0 < k * (D - 1) + 1 := Nat.succ_pos _
  have claim : ∀ T : Finset (Finset V), T ⊆ H → ∃ c : Finset V → Fin (k * (D - 1) + 1),
      ∀ e ∈ T, ∀ f ∈ T, e ≠ f → (e ∩ f).Nonempty → c e ≠ c f := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ => ⟨0, hN⟩, by simp⟩
    | insert e T heT ih =>
      intro hsub
      have heH : e ∈ H := hsub (Finset.mem_insert_self _ _)
      obtain ⟨c, hc⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      obtain ⟨nb, hnb⟩ : ∃ nb : Finset (Finset V), nb = T.filter (fun f => (e ∩ f).Nonempty) :=
        ⟨_, rfl⟩
      have hcard : nb.card ≤ k * (D - 1) := by
        have hsub2 : nb ⊆ e.biUnion (fun v => (H.filter (fun g => v ∈ g)).erase e) := by
          intro f hf
          rw [hnb, Finset.mem_filter] at hf
          obtain ⟨hfT, v, hv⟩ := hf
          rw [Finset.mem_inter] at hv
          rw [Finset.mem_biUnion]
          refine ⟨v, hv.1, ?_⟩
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, hsub (Finset.mem_insert_of_mem hfT), hv.2⟩
          rintro rfl
          exact heT hfT
        calc nb.card ≤ (e.biUnion (fun v => (H.filter (fun g => v ∈ g)).erase e)).card :=
              Finset.card_le_card hsub2
          _ ≤ ∑ v ∈ e, ((H.filter (fun g => v ∈ g)).erase e).card := Finset.card_biUnion_le
          _ ≤ ∑ v ∈ e, (D - 1) := by
            apply Finset.sum_le_sum
            intro v hv
            rw [Finset.card_erase_of_mem (by rw [Finset.mem_filter]; exact ⟨heH, hv⟩)]
            exact Nat.sub_le_sub_right (hD v) 1
          _ = k * (D - 1) := by rw [Finset.sum_const, hk e heH, smul_eq_mul]
      have hlt : (nb.image c).card < k * (D - 1) + 1 :=
        Nat.lt_succ_of_le ((Finset.card_image_le).trans hcard)
      have hex : ∃ x : Fin (k * (D - 1) + 1), x ∉ nb.image c := by
        by_contra hcon
        have hall : ∀ y, y ∈ nb.image c := fun y => by_contra fun h => hcon ⟨y, h⟩
        have h2 : (nb.image c) = Finset.univ := Finset.eq_univ_of_forall hall
        rw [h2, Finset.card_univ, Fintype.card_fin] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨x, hx⟩ := hex
      have hkey : ∀ b ∈ T, (e ∩ b).Nonempty → c b ≠ x := by
        intro b hb hne h
        apply hx
        rw [Finset.mem_image]
        exact ⟨b, by rw [hnb, Finset.mem_filter]; exact ⟨hb, hne⟩, h⟩
      refine ⟨Function.update c e x, ?_⟩
      intro a ha b hb hab hne
      have hu : ∀ z, z ≠ e → Function.update c e x z = c z :=
        fun z hz => Function.update_of_ne hz _ _
      rw [Finset.mem_insert] at ha hb
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · have hbe : b ≠ e := fun h => heT (h ▸ hb)
          rw [ha, Function.update_self, hu b hbe]
          rw [ha] at hne
          exact (hkey b hb hne).symm
      · have hae : a ≠ e := fun h => heT (h ▸ ha)
        rcases hb with hb | hb
        · rw [hb, Function.update_self, hu a hae]
          rw [hb, Finset.inter_comm] at hne
          exact hkey a ha hne
        · have hbe : b ≠ e := fun h => heT (h ▸ hb)
          rw [hu a hae, hu b hbe]
          exact hc a ha b hb hab hne
  obtain ⟨c, hc⟩ := claim H (Finset.Subset.refl _)
  exact ⟨c, hc⟩
