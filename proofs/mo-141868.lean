import OMAStatements.S_mo_141868

namespace ZetaAux141868

universe v

theorem part1 (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (K : ℝ → Type) (push : ∀ t, H ≃ K t) (v dv : ℝ → H)
      (hv : ∀ t, HasDerivAt v (dv t) t) (hc : Continuous dv) :
      let u (t : ℝ) := push t (v t)
      let pullback (t : ℝ) := (push t).symm (u t)
      (∀ t, HasDerivAt pullback (dv t) t) ∧ Continuous (deriv pullback) := by
  intro u pullback
  have hp : pullback = v := by
    funext t
    simp [pullback, u]
  rw [hp]
  refine ⟨hv, ?_⟩
  have : deriv v = dv := by
    funext t
    exact (hv t).deriv
  rw [this]
  exact hc

theorem part2 (X : Type v) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (D : ℝ → X → E) (V : ℝ → X → E) (u : ℝ × E → ℝ) (v : ℝ → X → ℝ)
      (du : ℝ → X → (ℝ × E →L[ℝ] ℝ)) (dv : ℝ → X → ℝ)
      (h1 : ∀ t x, u (t, D t x) = v t x)
      (h2 : ∀ t x, HasDerivAt (fun s => D s x) (V t x) t)
      (h3 : ∀ t x, HasFDerivAt u (du t x) (t, D t x))
      (h4 : ∀ t x, HasDerivAt (fun s => v s x) (dv t x) t)
      (h5 : ∀ x, Continuous (fun t => dv t x)) :
      (∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x) ∧
      (∀ x, Continuous (fun t => du t x (1, 0) + du t x (0, V t x))) := by
  have key : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
    intro t x
    have hg : HasDerivAt (fun s => (s, D s x)) ((1 : ℝ), V t x) t :=
      (hasDerivAt_id t).prodMk (h2 t x)
    have hc := (h3 t x).comp_hasDerivAt t hg
    have hfun : (u ∘ fun s => (s, D s x)) = fun s => v s x := by
      funext s
      simp [h1]
    rw [hfun] at hc
    have := hc.unique (h4 t x)
    rw [← this, ← map_add]
    congr 1
    simp
  refine ⟨key, fun x => ?_⟩
  have : (fun t => du t x (1, 0) + du t x (0, V t x)) = fun t => dv t x := by
    funext t
    exact key t x
  rw [this]
  exact h5 x

theorem part3 (d w : ℝ → ℝ) (h0 : d 0 = 0) (hd : ∀ t, HasDerivAt d (w t) t) (hw : ¬ Continuous w) :
      let D (t x : ℝ) := x + d t
      let u (t x : ℝ) := x - d t
      (∀ x, D 0 x = x) ∧ (∀ t x, u t (D t x) = x) ∧
      (∀ t x, HasDerivAt (fun s => D s x) (w t) t) ∧
      (∀ t x, HasDerivAt (fun s => u s x) (-w t) t) ∧
      (∀ t x, HasDerivAt (u t) 1 x) ∧
      ¬ Continuous (fun t => -w t) ∧ Continuous (fun t => -w t + w t) := by
  intro D u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [D, h0]
  · intro t x; simp [D, u]
  · intro t x; exact (hd t).const_add x
  · intro t x; exact (hd t).const_sub x
  · intro t x
    simpa [u] using (hasDerivAt_id x).sub_const (d t)
  · intro h
    apply hw
    have h2 : Continuous (fun t => -(-w t)) := h.neg
    simpa only [neg_neg] using h2
  · simp
    exact continuous_const

end ZetaAux141868

theorem OMA.solution : type_of% @OMA.S_mo_141868.main :=
  ⟨fun H _ _ K push v dv hv hc => ZetaAux141868.part1 H K push v dv hv hc,
   fun X E _ _ D V u v du dv h1 h2 h3 h4 h5 => ZetaAux141868.part2 X E D V u v du dv h1 h2 h3 h4 h5,
   fun d w h0 hd hw => ZetaAux141868.part3 d w h0 hd hw⟩
