import OMAStatements.S_mo_40022

namespace ZetaAux
open OMA.S_mo_40022

theorem ext_of_dioid {n : ℕ} {t s : Tables n} (ht : IsDioid t) (hs : IsDioid s)
    (ha : t.add = s.add) (hm : t.mul = s.mul) (ho : t.one = s.one) : t = s := by
  have hz : t.zero = s.zero := by
    have h1 : t.add (t.zero, s.zero) = s.zero := (ht.2.2.1 s.zero).1
    have h2 : s.add (s.zero, t.zero) = t.zero := (hs.2.2.1 t.zero).1
    have hc : t.add (t.zero, s.zero) = t.add (s.zero, t.zero) := ht.2.1 _ _
    rw [← ha] at h2
    calc t.zero = t.add (s.zero, t.zero) := h2.symm
      _ = t.add (t.zero, s.zero) := hc.symm
      _ = s.zero := h1
  cases t
  cases s
  simp_all

theorem part1 (n : ℕ) :
    Nat.card {t : Tables n // IsDioid t} ≤ (n ^ (n * n)) ^ 2 * n := by
  let F : {t : Tables n // IsDioid t} →
      (Fin n × Fin n → Fin n) × (Fin n × Fin n → Fin n) × Fin n :=
    fun t => (t.1.add, t.1.mul, t.1.one)
  have hF : Function.Injective F := by
    intro t s h
    simp only [F, Prod.mk.injEq] at h
    exact Subtype.ext (ext_of_dioid t.2 s.2 h.1 h.2.1 h.2.2)
  have := Nat.card_le_card_of_injective F hF
  refine this.trans (le_of_eq ?_)
  simp [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card]
  ring

theorem part2 (n : ℕ) :
    Nat.card {t : Tables n // IsDioid t ∧ IsMaxAddition t} ≤
      n.factorial * (n ^ (n * n)) * n := by
  classical
  let F : {t : Tables n // IsDioid t ∧ IsMaxAddition t} →
      Equiv.Perm (Fin n) × (Fin n × Fin n → Fin n) × Fin n :=
    fun t => (Classical.choose t.2.2, t.1.mul, t.1.one)
  have hF : Function.Injective F := by
    intro t s h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨he, hm, ho⟩ := h
    have ht := Classical.choose_spec t.2.2
    have hs := Classical.choose_spec s.2.2
    have ha : t.1.add = s.1.add := by
      funext p
      rw [ht p.1 p.2, hs p.1 p.2, he]
    exact Subtype.ext (ext_of_dioid t.2.1 s.2.1 ha hm ho)
  have := Nat.card_le_card_of_injective F hF
  refine this.trans (le_of_eq ?_)
  simp [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_perm]
  ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_40022.main :=
  fun n => ⟨ZetaAux.part1 n, ZetaAux.part2 n⟩
