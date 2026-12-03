import OMAStatements.S_mo_419675

namespace ZetaAux419675
open OMA.S_mo_419675

lemma inc_pot : ∀ m a b : Fin 3, a ≠ m → b ≠ m →
    inc a b = (if b = m + 2 then (1:ℤ) else 0) - (if a = m + 2 then 1 else 0) := by decide

theorem sol : ∀ (D V F : Type) [Fintype D] [Fintype F] [DecidableEq F]
    (flip rot : Equiv.Perm D) (vertex : D → V) (face : D → F)
    (c : D → Fin 3) (outer : F),
    (∀ d, flip (flip d) = d) → (∀ d, flip d ≠ d) →
    (∀ d, vertex (rot d) = vertex d) →
    (∀ d, face (rot (flip d)) = face d) →
    (∀ d, c (flip d) = c d) →
    (∑ d, if face d = outer then inc (c d) (c (rot (flip d))) else 0) ≠ 0 →
    (∀ f, f ≠ outer → (∑ d, if face d = f then inc (c d) (c (rot (flip d))) else 0) = 0) →
    ∃ v, ∀ k : Fin 3, ∃ d, vertex d = v ∧ c d = k := by
  intro D V F _ _ _ flip rot vertex face c outer _ _ hv _ hc hout hother
  by_contra hcon
  push_neg at hcon
  choose m hm using hcon
  have h1 : ∑ d, inc (c d) (c (rot (flip d))) =
      ∑ f, ∑ d, (if face d = f then inc (c d) (c (rot (flip d))) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp
  have h2 : ∑ f, ∑ d, (if face d = f then inc (c d) (c (rot (flip d))) else 0) =
      ∑ d, (if face d = outer then inc (c d) (c (rot (flip d))) else 0) :=
    Finset.sum_eq_single outer (fun f _ hf => hother f hf)
      (fun h => absurd (Finset.mem_univ _) h)
  have h3 : ∑ d, inc (c d) (c (rot (flip d))) = ∑ e, inc (c e) (c (rot e)) := by
    have : ∀ d, inc (c d) (c (rot (flip d))) = inc (c (flip d)) (c (rot (flip d))) := by
      intro d; rw [hc]
    simp_rw [this]
    exact Equiv.sum_comp flip (fun e => inc (c e) (c (rot e)))
  let G : V → Fin 3 → ℤ := fun v k => if k = m v + 2 then 1 else 0
  have h4 : ∑ e, inc (c e) (c (rot e)) = ∑ e, (G (vertex e) (c (rot e)) - G (vertex e) (c e)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    exact inc_pot (m (vertex e)) (c e) (c (rot e)) (hm (vertex e) e rfl) (hm (vertex e) (rot e) (hv e))
  have h5 : ∑ e, G (vertex e) (c (rot e)) = ∑ e, G (vertex e) (c e) := by
    have : ∀ e, G (vertex e) (c (rot e)) = G (vertex (rot e)) (c (rot e)) := by
      intro e; rw [hv e]
    simp_rw [this]
    exact Equiv.sum_comp rot (fun e => G (vertex e) (c e))
  apply hout
  rw [← h2, ← h1, h3, h4, Finset.sum_sub_distrib, h5, sub_self]

end ZetaAux419675

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := ZetaAux419675.sol
