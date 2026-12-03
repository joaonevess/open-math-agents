import OMAStatements.S_mo_92470

namespace ZMitm
open OMA.S_mo_92470 Finset

theorem split_sum {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) (i : Fin m) :
    selectedSum A x i =
      selectedSum (fun i j => A i (halfSplit n (Sum.inl j))) (fun j => x (halfSplit n (Sum.inl j))) i +
      selectedSum (fun i j => A i (halfSplit n (Sum.inr j))) (fun j => x (halfSplit n (Sum.inr j))) i := by
  unfold selectedSum
  rw [← Equiv.sum_comp (halfSplit n), Fintype.sum_sum_type]

end ZMitm

open OMA.S_mo_92470

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  classical
  intro m n B A b _ _ L R target
  refine ⟨?_, ?_, ?_⟩
  · unfold sums
    exact (Finset.card_image_le).trans (by simp)
  · unfold sums
    exact (Finset.card_image_le).trans (by simp)
  · constructor
    · rintro ⟨x, hx⟩
      refine ⟨selectedSum L (fun j => x (halfSplit n (Sum.inl j))), ?_, ?_⟩
      · unfold sums
        simp
      · unfold sums
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun j => x (halfSplit n (Sum.inr j)), ?_⟩
        funext i
        have h1 := ZMitm.split_sum A x i
        have h2 := congrFun hx i
        simp only [Pi.sub_apply]
        show selectedSum R _ i = target i - selectedSum L _ i
        rw [← h2, h1]
        ring
    · rintro ⟨y, hy, hy2⟩
      unfold sums at hy hy2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy hy2
      obtain ⟨xl, rfl⟩ := hy
      obtain ⟨xr, hxr⟩ := hy2
      refine ⟨fun j => Sum.elim xl xr ((halfSplit n).symm j), ?_⟩
      funext i
      rw [ZMitm.split_sum A _ i]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      have := congrFun hxr i
      simp only [Pi.sub_apply] at this
      show selectedSum L xl i + selectedSum R xr i = target i
      rw [this]; ring
