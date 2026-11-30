import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn h f
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  obtain ⟨S, hS, b, hb⟩ := h (fun e => f (e.map emb))
  refine ⟨S.map emb, by rw [Finset.card_map, hS], b, fun e he he3 => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp he
  rw [Finset.card_map] at he3
  exact hb u hu he3
