import OMAStatements.S_mo_361037

namespace ZetaAux361037

open MeasureTheory Set

theorem gen (f w1 wk ρ : ℝ → ℝ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, w1 x * ρ x = wk x)
    (hZ : (∫ s, f s * w1 s ∂(volume.restrict (Ioo (0 : ℝ) 1))) ≠ 0)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (f s * wk s) / (∫ x, f x * wk x ∂(volume.restrict (Ioo (0 : ℝ) 1))) =
      ((f s * w1 s) / (∫ x, f x * w1 x ∂(volume.restrict (Ioo (0 : ℝ) 1))) * ρ s) /
        ∫ x, ((f x * w1 x) / (∫ y, f y * w1 y ∂(volume.restrict (Ioo (0 : ℝ) 1))) * ρ x)
          ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
  set Z := ∫ s, f s * w1 s ∂(volume.restrict (Ioo (0 : ℝ) 1)) with hZdef
  have hnum : (f s * w1 s) / Z * ρ s = (f s * wk s) / Z := by
    rw [← h s hs]; ring
  have hden : ∫ x, ((f x * w1 x) / Z * ρ x) ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
      (∫ x, f x * wk x ∂(volume.restrict (Ioo (0 : ℝ) 1))) / Z := by
    rw [← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only
    rw [← h x hx]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hZ]

theorem sol : ∀ (f : ℝ → ℝ),
      let μ := volume.restrict (Ioo (0 : ℝ) 1)
      let normalize := fun u : ℝ → ℝ => fun s => u s / ∫ x, u x ∂μ
      let post := fun w : ℝ → ℝ => normalize (fun s => f s * w s)
      let poisson := fun (lam : ℝ) (k : ℕ) (s : ℝ) => Real.exp (-lam * s) * s ^ k
      let binomial := fun (n k : ℕ) (s : ℝ) => s ^ k * (1 - s) ^ (n - k)
      (∀ (lam : ℝ) (k : ℕ), 0 < lam →
        (∫ s, f s * poisson lam 1 s ∂μ) ≠ 0 →
        ∀ s ∈ Ioo (0 : ℝ) 1,
          post (poisson lam k) s =
            normalize (fun x => post (poisson lam 1) x * (x ^ k / x)) s) ∧
      (∀ (n k : ℕ), 0 < n → k ≤ n →
        (∫ s, f s * binomial n 1 s ∂μ) ≠ 0 →
        ∀ s ∈ Ioo (0 : ℝ) 1,
          post (binomial n k) s =
            normalize (fun x => post (binomial n 1) x *
              (x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1)))) s) := by
  intro f μ normalize post poisson binomial
  refine ⟨?_, ?_⟩
  · intro lam k _ hZ s hs
    refine gen f (poisson lam 1) (poisson lam k) (fun x => x ^ k / x) ?_ hZ s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    simp only [poisson]
    field_simp
  · intro n k _ _ hZ s hs
    refine gen f (binomial n 1) (binomial n k)
      (fun x => x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1))) ?_ hZ s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    simp only [binomial]
    field_simp

end ZetaAux361037

theorem OMA.solution : type_of% @OMA.S_mo_361037.main := ZetaAux361037.sol
