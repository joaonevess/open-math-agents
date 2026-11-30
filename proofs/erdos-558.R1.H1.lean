import OMAReductions.R_erdos_558_R1
import Mathlib.Combinatorics.Pigeonhole

namespace A5R558

open OMA.S_erdos_558

theorem forces_exists (k s t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    Forces k s t (k * s + ((t - 1) * (k * 2 ^ (k * s)) + 1)) := by
  classical
  intro c
  let L : Finset (Fin (k * s + ((t - 1) * (k * 2 ^ (k * s)) + 1))) :=
    Finset.univ.map (Fin.castAddEmb ((t - 1) * (k * 2 ^ (k * s)) + 1))
  let Rt : Finset (Fin (k * s + ((t - 1) * (k * 2 ^ (k * s)) + 1))) :=
    Finset.univ.map (Fin.natAddEmb (k * s))
  have hL : L.card = k * s := by simp [L]
  have hR : Rt.card = (t - 1) * (k * 2 ^ (k * s)) + 1 := by simp [Rt]
  have hdisj : Disjoint L Rt := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [L, Rt, Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, hz⟩ := hx'
    have := congrArg Fin.val hz
    have hy : ((Fin.castAddEmb ((t - 1) * (k * 2 ^ (k * s)) + 1)) y).val = y.val := rfl
    have hz' : ((Fin.natAddEmb (k * s)) z).val = k * s + z.val := rfl
    rw [hy, hz'] at this
    have := y.isLt
    omega
  have hv : ∀ v : Fin (k * s + ((t - 1) * (k * 2 ^ (k * s)) + 1)),
      ∃ p : Fin k × Finset (Fin (k * s + ((t - 1) * (k * 2 ^ (k * s)) + 1))),
        p.2 ⊆ L ∧ p.2.card = s ∧ ∀ u ∈ p.2, c s(u, v) = p.1 := by
    intro v
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := L) (t := Finset.univ) (f := fun u => c s(u, v)) (n := s)
      (fun _ _ => Finset.mem_univ _) hne (by simp [hL])
    obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hi
    refine ⟨(i, S), hS.trans (Finset.filter_subset _ _), hScard, fun u hu => ?_⟩
    have := hS hu
    simp only [Finset.mem_filter] at this
    exact this.2
  choose F hF using hv
  have hmaps : ∀ v ∈ Rt, F v ∈ (Finset.univ : Finset (Fin k)) ×ˢ L.powerset := by
    intro v _
    simp [Finset.mem_product, Finset.mem_powerset, (hF v).1]
  have hcardT : ((Finset.univ : Finset (Fin k)) ×ˢ L.powerset).card * (t - 1) < Rt.card := by
    rw [Finset.card_product, Finset.card_powerset, hL, hR, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm]
    omega
  obtain ⟨p, -, hp⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcardT
  have hfib : t ≤ (Rt.filter (fun v => F v = p)).card := by omega
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hfib
  have hTF : ∀ v ∈ T, v ∈ Rt ∧ F v = p := fun v hv => by
    have := hT hv
    simpa only [Finset.mem_filter] using this
  obtain ⟨v0, hv0⟩ : (Rt.filter (fun v => F v = p)).Nonempty := Finset.card_pos.mp (by omega)
  have hv0' := (Finset.mem_filter.mp hv0).2
  have hpS : p.2 ⊆ L ∧ p.2.card = s := by
    rw [← hv0']
    exact ⟨(hF v0).1, (hF v0).2.1⟩
  refine ⟨p.1, p.2, T, ?_, hpS.2, hTcard, ?_⟩
  · exact Finset.disjoint_of_subset_left hpS.1
      (Finset.disjoint_of_subset_right (fun v hv => (hTF v hv).1) hdisj)
  · intro u hu v hv
    have h1 := (hF v).2.2
    rw [(hTF v hv).2] at h1
    exact h1 u hu

end A5R558

theorem OMA.solution : OMA.R_erdos_558_R1.H1 := by
  intro k s t hk _ ht
  exact Nat.sInf_mem (s := {m | OMA.S_erdos_558.Forces k s t m})
    ⟨_, A5R558.forces_exists k s t hk ht⟩
