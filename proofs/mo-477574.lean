import OMAStatements.S_mo_477574

namespace ZetaAux
open OMA.S_mo_477574 MeasureTheory ProbabilityTheory
open scoped ENNReal

def G1 : SimpleGraph (Fin 4) where
  Adj a b := a.val / 2 = b.val / 2 ∧ a ≠ b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def G2 : SimpleGraph (Fin 4) where
  Adj a b := a.val % 2 = b.val % 2 ∧ a ≠ b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance : DecidableRel G1.Adj := fun a b => by
  unfold G1; exact inferInstanceAs (Decidable (_ ∧ _))
instance : DecidableRel G2.Adj := fun a b => by
  unfold G2; exact inferInstanceAs (Decidable (_ ∧ _))

lemma deg1 (v : Fin 4) : graphDegree G1 v = 1 := by
  unfold graphDegree
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  fin_cases v <;> decide

lemma deg2 (v : Fin 4) : graphDegree G2 v = 1 := by
  unfold graphDegree
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  fin_cases v <;> decide

lemma ne12 : G1 ≠ G2 := by
  intro h
  have : G1.Adj 0 1 ↔ G2.Adj 0 1 := by rw [h]
  revert this; decide

lemma pois : poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < 1 := by
  rw [poissonMeasure_singleton]
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h3 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    simpa using h2
  have e : Real.exp (-((1 : NNReal) : ℝ)) * ((1 : NNReal) : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) =
      Real.exp (-1) := by simp
  rw [e]
  have h5 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h5, ← ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  refine ⟨(PMF.uniformOfFintype Bool).map (fun b => if b then ZetaAux.G1 else ZetaAux.G2), ?_, ?_⟩
  · refine ⟨ZetaAux.G1, ZetaAux.G2, ZetaAux.ne12, ?_, ?_⟩
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨true, by simp, by simp⟩
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨false, by simp, by simp⟩
  · intro v
    have hmap : ((PMF.uniformOfFintype Bool).map
        (fun b => if b then ZetaAux.G1 else ZetaAux.G2)).map
          (fun G => OMA.S_mo_477574.graphDegree G v) = PMF.pure 1 := by
      rw [PMF.map_comp]
      have : ((fun G => OMA.S_mo_477574.graphDegree G v) ∘
          (fun b : Bool => if b then ZetaAux.G1 else ZetaAux.G2)) = Function.const Bool 1 := by
        funext b
        cases b <;> simp [Function.const, ZetaAux.deg1, ZetaAux.deg2]
      rw [this]
      exact PMF.map_const _ _
    refine ⟨hmap, ?_⟩
    rw [hmap, PMF.pure_apply_self]
    exact ZetaAux.pois
