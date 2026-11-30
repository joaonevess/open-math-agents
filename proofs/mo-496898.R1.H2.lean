import OMAReductions.R_mo_496898_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  have hp2 := hp.two_le
  have hcard : ((Finset.range (p-1)).image (fun n => (n+2).factorial % p)).card <
      (Finset.range p).card := by
    rw [Finset.card_range]
    calc ((Finset.range (p-1)).image (fun n => (n+2).factorial % p)).card
        ≤ (Finset.range (p-1)).card := Finset.card_image_le
      _ = p - 1 := Finset.card_range _
      _ < p := by omega
  obtain ⟨c, hc, hcS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨⟨c, Finset.mem_range.mp hc⟩, fun n hn => hcS ?_⟩
  change (n+2).factorial % p = c at hn
  rw [← hn]
  rcases lt_or_ge n (p-1) with h | h
  · exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr h, rfl⟩
  · have h0 : (n+2).factorial % p = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp.pos (by omega))
    rw [h0]
    refine Finset.mem_image.mpr ⟨p-2, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show p - 2 + 2 = p by omega]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp.pos le_rfl)
