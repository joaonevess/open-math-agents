import OMAStatements.S_mo_316816

namespace ZetaAux

open OMA.S_mo_316816

theorem node_inj (T : ℕ) : Function.Injective (fun i : Fin (T + 1) => (node i : ℝ)) := by
  intro i j h
  have h' : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
    have := congrArg (fun x : ℝ => x⁻¹) h
    simpa [node] using this
  have : i.val + 1 = j.val + 1 := by exact_mod_cast h'
  exact Fin.ext (by omega)

theorem moment (T : ℕ) (t : ℕ) (ht : t < T + 1) :
    ∑ i : Fin (T + 1), weight i * (node i) ^ t = if t = 0 then 1 else 0 := by
  have hinj : Set.InjOn (node : Fin (T + 1) → ℝ) (Finset.univ : Finset (Fin (T + 1))) :=
    fun i _ j _ h => node_inj T h
  have hdeg : (Polynomial.X ^ t : Polynomial ℝ).degree < (Finset.univ : Finset (Fin (T + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast ht
  have := Lagrange.eq_interpolate hinj hdeg
  have h0 := congrArg (Polynomial.eval 0) this
  rw [Lagrange.interpolate_apply] at h0
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at h0
  rw [zero_pow_eq] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [weight, mul_comm]

theorem combo (T : ℕ) (c : Fin (T + 1) → ℝ) (g : ℕ) :
    ∑ i : Fin (T + 1), weight i *
      ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val = c 0 := by
  have h1 : ∀ i : Fin (T + 1), (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ = node i * (Real.log g)⁻¹ := by
    intro i
    rw [Nat.cast_pow, Real.log_pow, mul_inv, node]
  simp_rw [h1, mul_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ t : Fin (T + 1), ∑ i : Fin (T + 1), weight i * (c t * (node i ^ t.val * (Real.log g)⁻¹ ^ t.val))
      = c t * (Real.log g)⁻¹ ^ t.val * (if t.val = 0 then 1 else 0) := by
    intro t
    rw [← moment T t.val t.isLt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [h2]
  rw [Finset.sum_eq_single (0 : Fin (T + 1))]
  · simp
  · intro t _ ht
    have : t.val ≠ 0 := fun h => ht (Fin.ext h)
    simp [this]
  · simp

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  intro T b c h
  have key : ∀ g : ℕ, (∑ i : Fin (T + 1), OMA.S_mo_316816.weight i * b (g ^ (i.val + 1))) - c 0 =
      ∑ i : Fin (T + 1), OMA.S_mo_316816.weight i *
        (b (g ^ (i.val + 1)) - ∑ t : Fin (T + 1),
          c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) := by
    intro g
    rw [← ZetaAux.combo T c g]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have e : (fun g : ℕ => (∑ i : Fin (T + 1), OMA.S_mo_316816.weight i * b (g ^ (i.val + 1))) - c 0) =
      fun g : ℕ => ∑ i : Fin (T + 1), OMA.S_mo_316816.weight i *
        (b (g ^ (i.val + 1)) - ∑ t : Fin (T + 1),
          c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) := funext key
  rw [e]
  have hbig : ∀ i ∈ (Finset.univ : Finset (Fin (T + 1))),
      (fun g : ℕ => OMA.S_mo_316816.weight i *
        (b (g ^ (i.val + 1)) - ∑ t : Fin (T + 1),
          c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val)) =O[Filter.atTop]
        (fun g : ℕ => (g : ℝ)⁻¹) := by
    intro i _
    refine Asymptotics.IsBigO.const_mul_left ?_ _
    have hT : Filter.Tendsto (fun g : ℕ => g ^ (i.val + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by omega)
    have h2 := h.comp_tendsto hT
    refine h2.trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with g hg
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hle : (g : ℝ) ≤ ((g ^ (i.val + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      calc (g : ℝ) = (g : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (g : ℝ) ^ (i.val + 1) := pow_le_pow_right₀ hg' (by omega)
    have hpos : (0 : ℝ) < g := by linarith
    simp only [Function.comp, one_mul, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.2 (lt_of_lt_of_le hpos hle)), abs_of_pos (inv_pos.2 hpos)]
    exact inv_anti₀ hpos hle
  refine Asymptotics.IsBigO.congr_left (Asymptotics.IsBigO.sum hbig) ?_
  intro g
  simp [Finset.sum_apply]
