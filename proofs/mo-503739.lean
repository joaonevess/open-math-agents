import OMAStatements.S_mo_503739

namespace ZetaAux

open OMA.S_mo_503739

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup M] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M]

def resLin (K : LieSubalgebra ℝ L) (n : ℕ) : Cochain L M n →ₗ[ℝ] Cochain K M n where
  toFun f := f.compLinearMap K.incl.toLinearMap
  map_add' f g := by ext v; simp
  map_smul' c f := by ext v; simp

theorem resLin_apply (K : LieSubalgebra ℝ L) (n : ℕ) (f : Cochain L M n) (x : Fin n → K) :
    resLin K n f x = f (fun i => (x i : L)) := rfl

theorem resLin_surj (K : LieSubalgebra ℝ L) (n : ℕ) :
    Function.Surjective (resLin (M := M) K n) := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.incl.toLinearMap
    (by
      rw [LinearMap.ker_eq_bot]
      intro a b h
      exact Subtype.ext h)
  intro g
  refine ⟨g.compLinearMap P, ?_⟩
  ext x
  have hP' : ∀ y : K, P (y : L) = y := fun y => LinearMap.congr_fun hP y
  simp [resLin, hP']

theorem res_diff (K : LieSubalgebra ℝ L) : ∀ (n : ℕ) (f : Cochain L M n) (x : Fin (n + 1) → K),
    differential n (resLin K n f) x = differential n f (fun i => (x i : L))
  | 0, f, x => by
    simp only [differential, actionSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LieSubalgebra.coe_bracket_of_module]
    rfl
  | n + 1, f, x => by
    have ha : actionSum (resLin K (n + 1) f) x = actionSum f (fun i => (x i : L)) := by
      simp only [actionSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rfl
    have hb : bracketSum (resLin K (n + 1) f) x = bracketSum f (fun i => (x i : L)) := by
      simp only [bracketSum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · congr 1
        rw [resLin_apply]
        congr 1
        funext k
        refine Fin.cases ?_ (fun k => ?_) k
        · simp
        · simp
      · rfl
    simp only [differential]
    rw [ha, hb]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_503739.main := by
  intro L M _ _ _ _ _ _ G _ pb K
  exact ⟨ZetaAux.resLin K, ZetaAux.resLin_surj K, ZetaAux.resLin_apply K, ZetaAux.res_diff K⟩
