import OMAStatements.S_mo_154761

namespace ZetaAux

open Matrix

def M : GL (Fin 2) (ZMod 2) := ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩

theorem M_cube : M ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  decide

theorem M_ne_one : M ≠ 1 := by
  intro h
  have := congrArg (fun g : GL (Fin 2) (ZMod 2) => (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0) h
  revert this
  decide

theorem M_order : orderOf M = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime M_cube M_ne_one

theorem card_G : Nat.card (Subgroup.zpowers M) = 3 := by
  rw [Nat.card_zpowers, M_order]

theorem irr : OMA.S_mo_154761.IsIrreducible (Subgroup.zpowers M) := by
  refine ⟨by norm_num, ?_⟩
  intro W hW
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hb
  have hM : ∀ u ∈ W, (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ u ∈ W :=
    fun u hu => hW M (Subgroup.mem_zpowers M) u hu
  have h1 : (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v ∈ W := hM v hv
  have h2 : (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ((M : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v)
      ∈ W := hM _ h1
  have key : ∀ v w : Fin 2 → ZMod 2, v ≠ 0 → w = 0 ∨ w = v ∨
      w = (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v ∨
      w = (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ((M : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v) := by
    decide
  rw [eq_top_iff]
  intro w _
  rcases key v w hv0 with h | h | h | h <;> rw [h]
  · exact W.zero_mem
  · exact hv
  · exact h1
  · exact h2

end ZetaAux

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154761.main) := by
  intro h
  have habs := h (ZMod 2) 2 (Subgroup.zpowers ZetaAux.M)
    (by rw [ZetaAux.card_G, ZMod.ringChar_zmod_n]; decide) ZetaAux.irr
  obtain ⟨-, habs⟩ := habs
  obtain ⟨ω, hω⟩ : ∃ ω : AlgebraicClosure (ZMod 2), ω ^ 2 + ω + 1 = 0 := by
    have hd : (Polynomial.X ^ 2 + Polynomial.X + 1 :
        Polynomial (AlgebraicClosure (ZMod 2))).degree ≠ 0 := by
      have : (Polynomial.X ^ 2 + Polynomial.X + 1 :
          Polynomial (AlgebraicClosure (ZMod 2))).degree = 2 := by compute_degree!
      rw [this]; norm_num
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨x, by simpa [Polynomial.IsRoot] using hx⟩
  have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
    have h0 : (2 : ZMod 2) = 0 := by decide
    have : (2 : AlgebraicClosure (ZMod 2)) = algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 :=
      (map_ofNat _ 2).symm
    rw [this, h0, map_zero]
  have hω2 : ω ^ 2 = ω + 1 := by linear_combination hω - (ω + 1) * h2
  set w₀ : Fin 2 → AlgebraicClosure (ZMod 2) := ![1, ω] with hw₀
  set W : Submodule (AlgebraicClosure (ZMod 2)) (Fin 2 → AlgebraicClosure (ZMod 2)) :=
    Submodule.span _ {w₀} with hW
  have hMw : ((ZetaAux.M : Matrix (Fin 2) (Fin 2) (ZMod 2)).map
      (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))) *ᵥ w₀ = ω • w₀ := by
    ext i
    fin_cases i
    · simp [ZetaAux.M, hw₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [ZetaAux.M, hw₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hω2
  have hMW : ∀ v ∈ W, ((ZetaAux.M : Matrix (Fin 2) (Fin 2) (ZMod 2)).map
      (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))) *ᵥ v ∈ W := by
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [Matrix.mulVec_smul, hMw, smul_comm]
    exact W.smul_mem _ (W.smul_mem _ (Submodule.subset_span rfl))
  have hinv : ∀ g ∈ Subgroup.zpowers ZetaAux.M, ∀ v ∈ W,
      ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)).map
        (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))) *ᵥ v ∈ W := by
    intro g hg v hv
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rw [← zpow_mod_orderOf, ZetaAux.M_order]
    have hk : k % ((3 : ℕ) : ℤ) = 0 ∨ k % ((3 : ℕ) : ℤ) = 1 ∨ k % ((3 : ℕ) : ℤ) = 2 := by omega
    rcases hk with hk | hk | hk <;> rw [hk]
    · simpa using hv
    · simpa using hMW v hv
    · have : ((ZetaAux.M ^ (2 : ℤ) : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
          (ZetaAux.M : Matrix (Fin 2) (Fin 2) (ZMod 2)) * (ZetaAux.M : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
        rw [zpow_two]; rfl
      rw [this, Matrix.map_mul, ← Matrix.mulVec_mulVec]
      exact hMW _ (hMW v hv)
  have hne : w₀ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [hw₀] at this
  rcases habs _ W hinv with h | h
  · exact hne ((Submodule.span_singleton_eq_bot).1 h)
  · have hm : (![0, 1] : Fin 2 → AlgebraicClosure (ZMod 2)) ∈ W := by rw [h]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [hw₀] at h0 h1
    rw [h0] at h1
    simp at h1
