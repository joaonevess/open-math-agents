import OMAStatements.S_mo_195070

namespace ZetaAux
open OMA.S_mo_195070

def IPred (a1 a2 b1 b2 c1 c2 : ℤ) : Prop :=
  (2 * c1 - a1 - b1) * (2 * c1 - a1 - b1) + (2 * c2 - a2 - b2) * (2 * c2 - a2 - b2) ≤
    (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2)

instance (a1 a2 b1 b2 c1 c2 : ℤ) : Decidable (IPred a1 a2 b1 b2 c1 c2) := by
  unfold IPred; infer_instance

lemma real_iff (a1 a2 b1 b2 c1 c2 : ℤ) :
    InDiamDisc ((a1 : ℝ), (a2 : ℝ)) ((b1 : ℝ), (b2 : ℝ)) ((c1 : ℝ), (c2 : ℝ)) ↔
      IPred a1 a2 b1 b2 c1 c2 := by
  unfold InDiamDisc IPred
  simp only
  constructor
  · intro h
    have : (((2 * c1 - a1 - b1) * (2 * c1 - a1 - b1) + (2 * c2 - a2 - b2) * (2 * c2 - a2 - b2) : ℤ) : ℝ) ≤
        (((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) : ℤ) : ℝ) := by
      push_cast
      nlinarith [h]
    exact_mod_cast this
  · intro h
    have h' : (((2 * c1 - a1 - b1) * (2 * c1 - a1 - b1) + (2 * c2 - a2 - b2) * (2 * c2 - a2 - b2) : ℤ) : ℝ) ≤
        (((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    nlinarith [h']

lemma achieves_of (n k : ℕ) (a b : Fin n → ℤ)
    (hinj : ∀ i j, a i = a j → b i = b j → i = j)
    (hk : ∀ i j : Fin n, i ≠ j →
      (Finset.univ.filter (fun l : Fin n => IPred (a i) (b i) (a j) (b j) (a l) (b l))).card ≤ k) :
    Achieves n k := by
  refine ⟨fun i => ((a i : ℝ), (b i : ℝ)), ?_, ?_⟩
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact hinj i j (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  · intro i j hij
    refine le_trans (le_of_eq ?_) (hk i j hij)
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact real_iff _ _ _ _ _ _

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_195070.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact ZetaAux.achieves_of 6 3 ![-12, -7, -11, -4, 0, 4] ![2, 12, -4, 11, -1, 2] (by decide) (by decide)
  · exact ZetaAux.achieves_of 7 4 ![11, -12, -7, -12, -11, 10, 4] ![3, -2, 12, 7, -6, 2, -7] (by decide) (by decide)
  · exact ZetaAux.achieves_of 8 4 ![15, -14, 14, -10, 15, -1, -11, -15] ![-13, -7, -4, 4, -15, 12, -15, -13] (by decide) (by decide)
