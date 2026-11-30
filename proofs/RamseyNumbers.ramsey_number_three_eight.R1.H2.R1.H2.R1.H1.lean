import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1
import Mathlib

open SimpleGraph Finset
open scoped Classical

namespace A5Ram

noncomputable def cc (G : SimpleGraph (Fin 27)) (v u : Fin 27) : ℕ :=
  (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card

noncomputable def S1 (G : SimpleGraph (Fin 27)) (v : Fin 27) : ℕ :=
  ∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), 2 ^ (5 * cc G v u)

noncomputable def Phi (G : SimpleGraph (Fin 27)) (v : Fin 27) : ℕ :=
  (S1 G v + 7) * ((∑ u ∈ univ.filter (fun u => G.Adj v u), (S1 G u) ^ 2) + 3) *
    ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (S1 G u) ^ 3 * (cc G v u + 1)) + 1)

lemma cc_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v u : Fin 27) :
    cc J (e v) (e u) = cc G v u := by
  unfold cc
  symm
  apply Finset.card_equiv e.toEquiv
  intro w
  simp [e.map_adj_iff]

lemma S1_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27) :
    S1 J (e v) = S1 G v := by
  unfold S1
  symm
  apply Finset.sum_equiv e.toEquiv
  · intro u
    simp [e.map_adj_iff]
  · intro u _
    simp [cc_iso]

lemma Phi_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27) :
    Phi G v = Phi J (e v) := by
  unfold Phi
  rw [S1_iso e v]
  have hA : ∑ u ∈ univ.filter (fun u => G.Adj v u), (S1 G u) ^ 2 =
      ∑ u ∈ univ.filter (fun u => J.Adj (e v) u), (S1 J u) ^ 2 := by
    apply Finset.sum_equiv e.toEquiv
    · intro u; simp [e.map_adj_iff]
    · intro u _; simp [S1_iso]
  have hB : ∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (S1 G u) ^ 3 * (cc G v u + 1) =
      ∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u), (S1 J u) ^ 3 * (cc J (e v) u + 1) := by
    apply Finset.sum_equiv e.toEquiv
    · intro u; simp [e.map_adj_iff]
    · intro u _; simp [S1_iso, cc_iso]
  rw [hA, hB]

end A5Ram

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1.H1 := by
  intro F hF G J ⟨e⟩
  subst hF
  show ∑ v, A5Ram.Phi G v = ∑ v, A5Ram.Phi J v
  exact Fintype.sum_equiv e.toEquiv _ _ (fun v => A5Ram.Phi_iso e v)

