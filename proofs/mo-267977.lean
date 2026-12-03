import OMAStatements.S_mo_267977

namespace ZetaAux

open OMA.S_mo_267977

theorem one_not_mem {H : Type*} [Monoid H] {P : Set H} (hP : PrimeIdeal H P) : (1 : H) ∉ P := by
  intro h1
  apply hP.1
  ext y
  simp only [Set.mem_univ, iff_true]
  simpa using hP.2.1 1 h1 y

theorem unit_not_mem {H : Type*} [Monoid H] {P : Set H} (hP : PrimeIdeal H P) {u : H}
    (hu : IsUnit u) : u ∉ P := by
  obtain ⟨v, rfl⟩ := hu
  intro h
  have := hP.2.1 _ h (↑v⁻¹)
  rw [Units.mul_inv] at this
  exact one_not_mem hP this

theorem pow_mem_imp {H : Type*} [Monoid H] {P : Set H} (hP : PrimeIdeal H P) (x : H) (k : ℕ)
    (hk : x ^ k ∈ P) : x ∈ P := by
  induction k with
  | zero => exact absurd (by simpa using hk) (one_not_mem hP)
  | succ k ih =>
    rw [pow_succ] at hk
    exact (hP.2.2 _ _ hk).elim ih id

theorem eq_nonunits {H : Type*} [Monoid H] {P : Set H} (hP : PrimeIdeal H P) (k : ℕ)
    (hsub : nonunitsPower H k ⊆ P) : P = OMA.S_mo_267977.nonunits H := by
  ext x
  constructor
  · intro hx hu
    exact unit_not_mem hP hu hx
  · intro hx
    apply pow_mem_imp hP x k
    apply hsub
    refine ⟨fun _ => x, fun _ => hx, ?_⟩
    simp [List.ofFn_const, List.prod_replicate]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  intro H _ k hk
  unfold OMA.S_mo_267977.mu
  apply csSup_le'
  intro n hn
  obtain ⟨P, h0, hP⟩ := hn
  by_contra hlt
  rw [not_le] at hlt
  have h1 := hP ⟨0, by omega⟩
  have h2 := hP ⟨1, by omega⟩
  have e : Fin.castSucc (⟨1, by omega⟩ : Fin n) = Fin.succ (⟨0, by omega⟩ : Fin n) := by
    ext; simp
  rw [e] at h2
  have e0 : Fin.castSucc (⟨0, by omega⟩ : Fin n) = 0 := by ext; simp
  rw [e0, h0] at h1
  have hs1 : OMA.S_mo_267977.nonunitsPower H k ⊆ P (Fin.succ ⟨0, by omega⟩) := h1.2.subset
  have hs2 : OMA.S_mo_267977.nonunitsPower H k ⊆ P (Fin.succ ⟨1, by omega⟩) :=
    hs1.trans (h2.2.subset)
  have q1 := ZetaAux.eq_nonunits h1.1 k hs1
  have q2 := ZetaAux.eq_nonunits h2.1 k hs2
  exact h2.2.ne (q1.trans q2.symm)
