import OMAStatements.S_mo_179742

namespace ZetaAux
open OMA.S_mo_179742

lemma tri_eq (m : ℕ) : 8 * tri m + 1 = (2 * m + 1) ^ 2 := by
  unfold tri
  obtain ⟨c, hc⟩ : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  rw [hc, Nat.mul_div_cancel_left c (by norm_num)]
  have h : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
  rw [h, hc]
  ring

lemma sum_sq (k : ℕ) (f : Fin k → ℕ) :
    ∑ i, (2 * f i + 1) ^ 2 = 8 * ∑ i, tri (f i) + k := by
  have h : ∀ i, (2 * f i + 1) ^ 2 = 8 * tri (f i) + 1 := fun i => (tri_eq (f i)).symm
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

def e (n k : ℕ) :
    {f : Fin k → ℕ // (∑ i, tri (f i)) = n} ≃
    {g : Fin k → ℕ // (∀ i, ∃ m : ℕ, g i = 2 * m + 1) ∧ (∑ i, (g i) ^ 2) = 8 * n + k} where
  toFun f := ⟨fun i => 2 * f.1 i + 1, fun i => ⟨f.1 i, rfl⟩, by rw [sum_sq, f.2]⟩
  invFun g := ⟨fun i => (g.1 i - 1) / 2, by
    obtain ⟨hg1, hg2⟩ := g.2
    have h : ∀ i, (g.1 i) ^ 2 = 8 * tri ((g.1 i - 1) / 2) + 1 := by
      intro i
      obtain ⟨m, hm⟩ := hg1 i
      have : (g.1 i - 1) / 2 = m := by omega
      rw [this, tri_eq, hm]
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum] at hg2
    simp at hg2
    omega⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    show (2 * f.1 i + 1 - 1) / 2 = f.1 i
    omega
  right_inv g := by
    apply Subtype.ext
    funext i
    obtain ⟨m, hm⟩ := g.2.1 i
    show 2 * ((g.1 i - 1) / 2) + 1 = g.1 i
    omega

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_179742.main :=
  fun n k => ⟨⟨ZetaAux.e n k⟩, Nat.card_congr (ZetaAux.e n k)⟩
