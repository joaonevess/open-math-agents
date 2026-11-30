import OMAReductions.R_Green68_green_68_variants_blocking_set_R1
import Mathlib

namespace A7G68H3

lemma sub_finite (F M : Type*) [Field F] [AddCommGroup M] [Module F M] [Finite M] :
    Finite (Submodule F M) :=
  Finite.of_injective (fun W : Submodule F M => (W : Set M)) SetLike.coe_injective

lemma pencil_le (p : ℕ) [Fact p.Prime] (x : Projectivization (ZMod p) (Fin 3 → ZMod p)) :
    {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
      Module.finrank (ZMod p) W = 2 ∧ x.submodule ≤ W}.ncard ≤ p + 1 := by
  set K := x.submodule with hK
  have hKr : Module.finrank (ZMod p) K = 1 := x.finrank_submodule
  have hVr : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by simp
  have hQr : Module.finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ K) = 2 := by
    have := Submodule.finrank_quotient_add_finrank K
    omega
  have : Finite ((Fin 3 → ZMod p) ⧸ K) :=
    Finite.of_surjective K.mkQ (Submodule.mkQ_surjective K)
  have := sub_finite (ZMod p) ((Fin 3 → ZMod p) ⧸ K)
  set S := {H : Submodule (ZMod p) ((Fin 3 → ZMod p) ⧸ K) | Module.finrank (ZMod p) H = 1}
  have hS : S.ncard = p + 1 := by
    rw [← Nat.card_coe_set_eq]
    have e : ↥S ≃ Projectivization (ZMod p) ((Fin 3 → ZMod p) ⧸ K) :=
      (Projectivization.equivSubmodule (ZMod p) ((Fin 3 → ZMod p) ⧸ K)).symm
    rw [Nat.card_congr e, Projectivization.card_of_finrank_two _ _ hQr, Nat.card_zmod]
  rw [← hS]
  apply Set.ncard_le_ncard_of_injOn (fun W => W.map K.mkQ)
  · intro W hW
    obtain ⟨hW2, hKW⟩ := hW
    have hcm : Submodule.comap K.mkQ (W.map K.mkQ) = W := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hKW]
    have hne_top : W.map K.mkQ ≠ ⊤ := by
      intro h
      rw [h, Submodule.comap_top] at hcm
      rw [← hcm, finrank_top] at hW2
      omega
    have hne_bot : W.map K.mkQ ≠ ⊥ := by
      intro h
      rw [h, Submodule.comap_bot, Submodule.ker_mkQ] at hcm
      rw [← hcm] at hW2
      omega
    have h1 := Submodule.finrank_lt hne_top
    have h2 : Module.finrank (ZMod p) (W.map K.mkQ) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero]; exact hne_bot
    show Module.finrank (ZMod p) (W.map K.mkQ) = 1
    omega
  · intro W₁ h₁ W₂ h₂ heq
    have e1 : Submodule.comap K.mkQ (W₁.map K.mkQ) = W₁ := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr h₁.2]
    have e2 : Submodule.comap K.mkQ (W₂.map K.mkQ) = W₂ := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr h₂.2]
    rw [← e1, ← e2]
    simp only at heq
    rw [heq]

end A7G68H3

open A7G68H3 in
theorem OMA.solution : OMA.R_Green68_green_68_variants_blocking_set_R1.H3 := by
  intro p _ E L hL
  classical
  have := sub_finite (ZMod p) (Fin 3 → ZMod p)
  have hfE : E.Finite := Set.toFinite E
  have hfL : L.Finite := Set.toFinite L
  let P : Projectivization (ZMod p) (Fin 3 → ZMod p) → Finset (Submodule (ZMod p) (Fin 3 → ZMod p)) :=
    fun x => (Set.toFinite {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
      Module.finrank (ZMod p) W = 2 ∧ x.submodule ≤ W}).toFinset
  have hsub : hfL.toFinset ⊆ hfE.toFinset.biUnion P := by
    intro W hW
    rw [Set.Finite.mem_toFinset] at hW
    obtain ⟨h2, x, hxE, hxW⟩ := hL W hW
    rw [Finset.mem_biUnion]
    exact ⟨x, (Set.Finite.mem_toFinset hfE).mpr hxE,
      (Set.Finite.mem_toFinset _).mpr ⟨h2, hxW⟩⟩
  rw [Set.ncard_eq_toFinset_card L hfL, Set.ncard_eq_toFinset_card E hfE]
  calc hfL.toFinset.card ≤ (hfE.toFinset.biUnion P).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ hfE.toFinset, (P x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ hfE.toFinset, (p + 1) := by
        apply Finset.sum_le_sum
        intro x _
        have := pencil_le p x
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at this
        exact this
    _ = hfE.toFinset.card * (p + 1) := by rw [Finset.sum_const, smul_eq_mul]
