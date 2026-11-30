import OMAReductions.R_mo_128381_R1


namespace A7MO128381

open OMA.S_mo_128381
open Classical

theorem mem_S {x : ℝ × ℝ} (hx : x ∈ S) :
    x = (0, 0) ∨ x = (0, 1) ∨ x = (1, 0) ∨ x = (1, 1) := by
  simpa [S] using hx

theorem card_S : S.card = 4 := by
  rw [S, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp

theorem one_le_d {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : 1 ≤ d x y := by
  rcases mem_S hx with rfl | rfl | rfl | rfl <;>
    rcases mem_S hy with rfl | rfl | rfl | rfl <;> simp_all [d]

/-- Unit distance between corners. -/
def adj0 (x y : S) : Prop := d x.1 y.1 = 1

theorem adj0_symm : Symmetric adj0 := by
  intro x y h
  unfold adj0 d at *
  linarith

theorem adj0_irrefl (x : S) : ¬ adj0 x x := by
  intro h
  unfold adj0 d at h
  simp at h

/-- The unit-distance graph on the corners (the 4-cycle). -/
noncomputable def G0 : SimpleGraph S where
  Adj := adj0
  symm := ⟨adj0_symm⟩
  loopless := ⟨adj0_irrefl⟩

theorem G0_adj (x y : S) : G0.Adj x y ↔ d x.1 y.1 = 1 := Iff.rfl

theorem G0_connected : G0.Connected := by
  have c0 : ((0 : ℝ), (0 : ℝ)) ∈ S := by simp [S]
  have key : ∀ u : S, G0.Reachable ⟨(0, 0), c0⟩ u := by
    rintro ⟨u, hu⟩
    rcases mem_S hu with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by rw [G0_adj]; norm_num [d])
    · exact SimpleGraph.Adj.reachable (by rw [G0_adj]; norm_num [d])
    · have h01 : ((0 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
      exact (SimpleGraph.Adj.reachable (G := G0) (u := ⟨(0, 0), c0⟩) (v := ⟨(0, 1), h01⟩)
        (by rw [G0_adj]; norm_num [d])).trans (SimpleGraph.Adj.reachable (by rw [G0_adj]; norm_num [d]))
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (key u).symm.trans (key v), ⟨⟨(0, 0), c0⟩⟩⟩

theorem sum_adj_one (T : SimpleGraph S) (hT : T.IsTree) :
    (∑ x : S, ∑ y : S, if T.Adj x y then (1 : ℝ) else 0) = 6 := by
  have h1 : ∀ x : S, (∑ y : S, if T.Adj x y then (1 : ℝ) else 0) = (T.degree x : ℝ) := by
    intro x
    rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp_rw [h1]
  rw [← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have h2 := hT.card_edgeFinset
  rw [Fintype.card_coe, card_S] at h2
  have h3 : T.edgeFinset.card = 3 := by omega
  rw [h3]; norm_num

theorem three_le_len (T : SimpleGraph S) (hT : T.IsTree) : 3 ≤ len S T := by
  unfold len
  have h := sum_adj_one T hT
  have hle : (∑ x : S, ∑ y : S, if T.Adj x y then (1 : ℝ) else 0) ≤
      ∑ x : S, ∑ y : S, if T.Adj x y then d x.1 y.1 else 0 := by
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro y _
    split_ifs with hadj
    · exact one_le_d x.2 y.2 (fun e => T.ne_of_adj hadj (Subtype.ext e))
    · exact le_refl _
  linarith

theorem len_le_of_le (T : SimpleGraph S) (hT : T.IsTree) (hle : T ≤ G0) : len S T = 3 := by
  unfold len
  have h := sum_adj_one T hT
  have heq : (∑ x : S, ∑ y : S, if T.Adj x y then d x.1 y.1 else 0) =
      ∑ x : S, ∑ y : S, if T.Adj x y then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    split_ifs with hadj
    · exact (G0_adj x y).mp (hle hadj)
    · rfl
  rw [heq, h]; norm_num

theorem f_S : f S = 3 := by
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hle, hT⟩ := G0_connected.exists_isTree_le
    exact ⟨T, hT, (len_le_of_le T hT hle).symm⟩
  · rintro w ⟨T, hT, rfl⟩
    exact three_le_len T hT

theorem sol : 3 ∈ {v : ℝ | ∃ P : Finset (ℝ × ℝ),
    (∀ p ∈ P, p ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) ∧ v = f P} := by
  refine ⟨S, ?_, f_S.symm⟩
  intro p hp
  rcases mem_S hp with rfl | rfl | rfl | rfl <;>
    simp [Set.mem_Icc, Prod.le_def]

end A7MO128381

theorem OMA.solution : OMA.R_mo_128381_R1.H1 := A7MO128381.sol
