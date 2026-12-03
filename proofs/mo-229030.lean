import OMAStatements.S_mo_229030

namespace ZetaAux

theorem hd (h : ℝ → ℝ) (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (k : ℕ) (y : ℝ) :
    HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h y) y := by
  have hd : Differentiable ℝ (iteratedDeriv k h) :=
    hh.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)
  rw [iteratedDeriv_succ]
  exact (hd y).hasDerivAt

theorem comp_hd (g f : ℝ → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => iteratedDeriv k g (f y))
      (iteratedDeriv (k + 1) g (f y) * iteratedDeriv 1 f y) y := by
  have h1 := hd f hf 0 y
  rw [iteratedDeriv_zero] at h1
  exact (hd g hg k (f y)).comp y h1

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_229030.main := by
  intro n hn f g hf hg x
  have c1 : ∀ y, iteratedDeriv 1 (g ∘ f) y =
      iteratedDeriv 1 g (f y) * iteratedDeriv 1 f y := by
    intro y
    have := ZetaAux.comp_hd g f hg hf 0 y
    rw [iteratedDeriv_zero] at this
    rw [iteratedDeriv_one]
    exact this.deriv
  have c2 : ∀ y, iteratedDeriv 2 (g ∘ f) y =
      iteratedDeriv 2 g (f y) * iteratedDeriv 1 f y * iteratedDeriv 1 f y +
        iteratedDeriv 1 g (f y) * iteratedDeriv 2 f y := by
    intro y
    rw [iteratedDeriv_succ, show iteratedDeriv 1 (g ∘ f) = fun y => iteratedDeriv 1 g (f y) *
      iteratedDeriv 1 f y from funext c1]
    exact ((ZetaAux.comp_hd g f hg hf 1 y).mul (ZetaAux.hd f hf 1 y)).deriv
  have c3 : ∀ y, iteratedDeriv 3 (g ∘ f) y =
      ((iteratedDeriv 3 g (f y) * iteratedDeriv 1 f y) * iteratedDeriv 1 f y +
        iteratedDeriv 2 g (f y) * iteratedDeriv 2 f y) * iteratedDeriv 1 f y +
        (iteratedDeriv 2 g (f y) * iteratedDeriv 1 f y) * iteratedDeriv 2 f y +
      ((iteratedDeriv 2 g (f y) * iteratedDeriv 1 f y) * iteratedDeriv 2 f y +
        iteratedDeriv 1 g (f y) * iteratedDeriv 3 f y) := by
    intro y
    rw [iteratedDeriv_succ, show iteratedDeriv 2 (g ∘ f) = fun y =>
      iteratedDeriv 2 g (f y) * iteratedDeriv 1 f y * iteratedDeriv 1 f y +
        iteratedDeriv 1 g (f y) * iteratedDeriv 2 f y from funext c2]
    exact ((((ZetaAux.comp_hd g f hg hf 2 y).mul (ZetaAux.hd f hf 1 y)).mul
      (ZetaAux.hd f hf 1 y)).add
      ((ZetaAux.comp_hd g f hg hf 1 y).mul (ZetaAux.hd f hf 2 y))).deriv
  have hI1 : Finset.Icc 1 1 = {1} := by decide
  have hI2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hI3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h11 : OMA.S_mo_229030.comps 1 1 = {![1]} := by decide
  have h21 : OMA.S_mo_229030.comps 2 1 = {![2]} := by decide
  have h22 : OMA.S_mo_229030.comps 2 2 = {![1, 1]} := by decide
  have h31 : OMA.S_mo_229030.comps 3 1 = {![3]} := by decide
  have h32 : OMA.S_mo_229030.comps 3 2 = {![1, 2], ![2, 1]} := by decide
  have h33 : OMA.S_mo_229030.comps 3 3 = {![1, 1, 1]} := by decide
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 := by
    rw [Finset.mem_Icc] at hn; omega
  rcases hn' with rfl | rfl | rfl
  · rw [c1, hI1, Finset.sum_singleton, h11, Finset.sum_singleton]
    simp [Nat.factorial, Fin.prod_univ_two, Fin.prod_univ_three]
  · rw [c2, hI2, Finset.sum_pair (by decide), h21, h22, Finset.sum_singleton, Finset.sum_singleton]
    simp [Nat.factorial, Fin.prod_univ_two, Fin.prod_univ_three]
    ring
  · rw [c3, hI3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), h31, h32, h33,
      Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_singleton]
    simp [Nat.factorial, Fin.prod_univ_two, Fin.prod_univ_three]
    ring
