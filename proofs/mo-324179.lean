import OMAStatements.S_mo_324179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324179.main := by
  intro X Y _ _ _ _ f hf hsec d hX
  obtain ⟨s, hs, hrs⟩ := hsec
  unfold OMA.S_mo_324179.CoverDimLE at hX ⊢
  intro ι _ U hUo hUc
  obtain ⟨k, V, hVo, hVc, hVsub, hVmul⟩ :=
    hX (fun i => f ⁻¹' U i) (fun i => (hUo i).preimage hf)
      (fun x => by
        obtain ⟨i, hi⟩ := hUc (f x)
        exact ⟨i, hi⟩)
  refine ⟨k, fun j => s ⁻¹' V j, fun j => (hVo j).preimage hs, fun y => ?_, fun j => ?_,
    fun y => ?_⟩
  · obtain ⟨j, hj⟩ := hVc (s y)
    exact ⟨j, hj⟩
  · obtain ⟨i, hi⟩ := hVsub j
    refine ⟨i, fun y hy => ?_⟩
    have h1 := hi hy
    simpa [hrs y] using h1
  · exact hVmul (s y)
