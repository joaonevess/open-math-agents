import OMAStatements.S_mo_230963

namespace ZetaAux

lemma d1 (c s d x : ℝ) :
    HasDerivAt (fun x => c * Real.cosh (s * (x - d))) (c * s * Real.sinh (s * (x - d))) x := by
  have h1 : HasDerivAt (fun x : ℝ => s * (x - d)) s x := by
    simpa using ((hasDerivAt_id x).sub_const d).const_mul s
  have h2 := (Real.hasDerivAt_cosh (s * (x - d))).comp x h1
  exact (h2.const_mul c).congr_deriv (by ring)

lemma d2 (c s d x : ℝ) :
    HasDerivAt (fun x => c * s * Real.sinh (s * (x - d))) (c * s * s * Real.cosh (s * (x - d))) x := by
  have h1 : HasDerivAt (fun x : ℝ => s * (x - d)) s x := by
    simpa using ((hasDerivAt_id x).sub_const d).const_mul s
  have h2 := (Real.hasDerivAt_sinh (s * (x - d))).comp x h1
  exact (h2.const_mul (c * s)).congr_deriv (by ring)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_230963.main := by
  intro lam L α hlam hL hα
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  set s := Real.sqrt lam with hsdef
  have hsh : 0 < Real.sinh (s * L / 2) := Real.sinh_pos_iff.2 (by positivity)
  set c := α / (s * Real.sinh (s * L / 2)) with hc
  have hcpos : 0 < c := by positivity
  have hcs : c * s * Real.sinh (s * L / 2) = α := by
    rw [hc]; field_simp
  have hu : OMA.S_mo_230963.u lam L α = fun x => c * Real.cosh (s * (x - L / 2)) := rfl
  have hu1 : deriv (OMA.S_mo_230963.u lam L α) = fun x => c * s * Real.sinh (s * (x - L / 2)) := by
    funext x
    rw [hu]
    exact (ZetaAux.d1 c s (L / 2) x).deriv
  have hu2 : deriv (deriv (OMA.S_mo_230963.u lam L α)) =
      fun x => c * s * s * Real.cosh (s * (x - L / 2)) := by
    funext x
    rw [hu1]
    exact (ZetaAux.d2 c s (L / 2) x).deriv
  have e0 : s * (0 - L / 2) = -(s * L / 2) := by ring
  have eL : s * (L - L / 2) = s * L / 2 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hu2, hu]
    simp only
    rw [← hss]
    ring
  · rw [hu1]
    simp only
    rw [e0, Real.sinh_neg]
    linarith
  · rw [hu1]
    simp only
    rw [eL]
    linarith
  · intro x hx
    rw [hu]
    simp only
    apply mul_le_mul_of_nonneg_left _ hcpos.le
    rw [Real.cosh_le_cosh]
    rw [e0, abs_neg]
    have h1 : |s * (x - L / 2)| = s * |x - L / 2| := by
      rw [abs_mul, abs_of_pos hs]
    rw [h1, abs_of_pos (by positivity : 0 < s * L / 2)]
    have h2 : |x - L / 2| ≤ L / 2 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    calc s * |x - L / 2| ≤ s * (L / 2) := mul_le_mul_of_nonneg_left h2 hs.le
      _ = s * L / 2 := by ring
  · rw [hu]
    simp only
    rw [e0, Real.cosh_neg, hc]
    field_simp
  · have : OMA.S_mo_230963.u 1 1 1 0 = Real.cosh (1 / 2) / Real.sinh (1 / 2) := by
      unfold OMA.S_mo_230963.u
      rw [Real.sqrt_one]
      have : (1 : ℝ) * (0 - 1 / 2) = -(1 / 2) := by ring
      rw [this, Real.cosh_neg]
      have : (1 : ℝ) * 1 / 2 = 1 / 2 := by ring
      rw [this]
      ring
    rw [this]
    have hp : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.2 (by norm_num)
    rw [gt_iff_lt, lt_div_iff₀ hp, one_mul]
    exact Real.sinh_lt_cosh _
  · intro lam' α' hlam' hα' M
    have hs' : 0 < Real.sqrt lam' := Real.sqrt_pos.2 hlam'
    set s' := Real.sqrt lam' with hs'def
    set t := α' / (s' * (|M| + 1)) with ht
    have htpos : 0 < t := by positivity
    have hy : 0 < Real.arsinh t := Real.arsinh_pos_iff.2 htpos
    refine ⟨2 * Real.arsinh t / s', by positivity, ?_⟩
    have e : s' * (2 * Real.arsinh t / s') / 2 = Real.arsinh t := by field_simp
    rw [e, Real.sinh_arsinh]
    have h1 : 1 ≤ Real.cosh (Real.arsinh t) := Real.one_le_cosh _
    have h2 : α' / s' * (1 / t) = |M| + 1 := by
      rw [ht]; field_simp
    calc M ≤ |M| := le_abs_self M
      _ < |M| + 1 := by linarith
      _ = α' / s' * (1 / t) := h2.symm
      _ ≤ α' / s' * (Real.cosh (Real.arsinh t) / t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right h1 htpos.le
