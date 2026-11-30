import OMAReductions.R_opg_three_4_flows_conjecture_R1

namespace A8Three4Flows

def color (x : ZMod 2 × ZMod 2) : Fin 3 :=
  if x.1 = 0 then 1 else if x.2 = 0 then 0 else 2

def c1 (i : Fin 3) : ZMod 2 := if i = 0 then 0 else 1

def c2 (i : Fin 3) : ZMod 2 := if i = 1 then 0 else 1

def w (i : Fin 3) (x : ZMod 2 × ZMod 2) : ZMod 2 := c1 i * x.1 + c2 i * x.2

lemma w_ne (x : ZMod 2 × ZMod 2) (i : Fin 3) (hx : x ≠ 0) (hi : color x ≠ i) : w i x ≠ 0 := by
  revert x i
  decide

lemma w_eq (x : ZMod 2 × ZMod 2) (i : Fin 3) (hi : color x = i) : w i x = 0 := by
  revert x i
  decide

end A8Three4Flows

open A8Three4Flows OMA.S_opg_three_4_flows_conjecture in
theorem OMA.solution : OMA.R_opg_three_4_flows_conjecture_R1.H1 := by
  intro V E _ _ _ ends hflow
  obtain ⟨f, hf0, hsum⟩ := hflow
  refine ⟨fun e => color (f e), fun i => ⟨fun e => (w i (f e), 0), ?_, ?_⟩⟩
  · intro e he
    have hne := w_ne (f e) i (hf0 e (Set.mem_univ e)) he
    intro h
    exact hne (congrArg Prod.fst h)
  · intro v
    have hv := hsum v
    simp only [Set.mem_univ, if_true] at hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    rw [Prod.fst_sum] at h1
    rw [Prod.snd_sum] at h2
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    rw [Finset.sum_congr rfl (g := fun e => (w i (f e), (0 : ZMod 2)))]
    · ext
      · rw [Prod.fst_sum]
        simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, mul_zero, add_zero,
          Prod.fst_zero]
      · rw [Prod.snd_sum]
        simp
    · intro e _
      split_ifs with h
      · rfl
      · simp only [Set.mem_setOf_eq, not_not] at h
        rw [w_eq (f e) i h]
        rfl
