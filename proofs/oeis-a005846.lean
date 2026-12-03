import OMAStatements.S_oeis_a005846

namespace ZetaAux

theorem exists_not_val (p : ℕ) (hp : p.Prime) : ∃ c : ZMod p, ∀ i : ZMod p, i ^ 2 + i ≠ c := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcon
  have hsurj : Function.Surjective (fun i : ZMod p => i ^ 2 + i) := by
    intro c
    by_contra hc
    exact hcon ⟨c, fun i hi => hc ⟨i, hi⟩⟩
  have hinj := Finite.injective_iff_surjective.2 hsurj
  have h01 : (0 : ZMod p) = -1 := hinj (by simp)
  have : (1 : ZMod p) = 0 := by linear_combination h01
  exact one_ne_zero this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a005846.main := by
  intro hK A
  set H : Finset ℕ := (Finset.range (A + 1)).image (fun i => i ^ 2 + i) with hH
  have hadm : OMA.S_oeis_a005846.Admissible H := by
    intro p hp
    obtain ⟨c, hc⟩ := ZetaAux.exists_not_val p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨(-c).val, ?_⟩
    intro h hh hdvd
    rw [hH, Finset.mem_image] at hh
    obtain ⟨i, _, rfl⟩ := hh
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact hc (i : ZMod p) (by linear_combination h0)
  obtain ⟨B, hB⟩ := (hK H hadm).nonempty
  have hB' : ∀ h ∈ H, (B + h).Prime := hB
  refine ⟨B, fun n hn => ?_⟩
  have := hB' (n ^ 2 + n) (Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩)
  rwa [add_comm] at this
