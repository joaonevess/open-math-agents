import OMAStatements.S_mo_293366

namespace ZetaAux

lemma ker_iff {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [IsSimpleModule A M] (e : A) (he : e * e = e)
    (hc : ∀ a : A, ∃ c : k, e * a * e = algebraMap k A c * e)
    (m : M) (hm : e • m ≠ 0) (a : A) :
    a • (e • m) = 0 ↔ ∀ b : A, e * b * a * e = 0 := by
  constructor
  · intro h b
    obtain ⟨c, hcc⟩ := hc (b * a)
    have h1 : (e * b * a * e) • m = 0 := by
      rw [mul_smul, mul_smul, mul_smul, h]
      simp
    have h2 : (e * b * a * e) • m = c • (e • m) := by
      have : e * b * a * e = algebraMap k A c * e := by rw [← hcc]; noncomm_ring
      rw [this, mul_smul, algebraMap_smul]
    rw [h2] at h1
    have : c = 0 := by
      rcases smul_eq_zero.mp h1 with h3 | h3
      · exact h3
      · exact absurd h3 hm
    have h4 : e * b * a * e = algebraMap k A c * e := by rw [← hcc]; noncomm_ring
    rw [h4, this]
    simp
  · intro h
    by_contra hne
    have hspan : Submodule.span A {a • (e • m)} = ⊤ := by
      rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span A {a • (e • m)}) with h5 | h5
      · exfalso
        apply hne
        have : a • (e • m) ∈ Submodule.span A {a • (e • m)} := Submodule.mem_span_singleton_self _
        rw [h5] at this
        simpa using this
      · exact h5
    have hmem : e • m ∈ Submodule.span A {a • (e • m)} := by rw [hspan]; trivial
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem
    apply hm
    calc e • m = e • (e • m) := by rw [← mul_smul, he]
      _ = e • (b • (a • (e • m))) := by rw [hb]
      _ = (e * b * a * e) • m := by simp only [mul_smul]
      _ = 0 := by rw [h b]; simp

lemma surj_aux {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (x : M) (hx : x ≠ 0) : Function.Surjective (LinearMap.toSpanSingleton A M x) := by
  intro y
  have hspan : Submodule.span A {x} = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span A {x}) with h5 | h5
    · exfalso
      apply hx
      have : x ∈ Submodule.span A {x} := Submodule.mem_span_singleton_self _
      rw [h5] at this
      simpa using this
    · exact h5
  have : y ∈ Submodule.span A {x} := by rw [hspan]; trivial
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp this
  exact ⟨a, by simpa using ha⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_293366.main := by
  intro k A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e he hc ⟨m, hm⟩ ⟨n, hn⟩
  have hM := ZetaAux.surj_aux (A := A) (e • m) hm
  have hN := ZetaAux.surj_aux (A := A) (e • n) hn
  have hker : LinearMap.ker (LinearMap.toSpanSingleton A M (e • m)) =
      LinearMap.ker (LinearMap.toSpanSingleton A N (e • n)) := by
    ext a
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    rw [ZetaAux.ker_iff (k := k) e he hc m hm a, ZetaAux.ker_iff (k := k) e he hc n hn a]
  exact ⟨(LinearMap.quotKerEquivOfSurjective _ hM).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective _ hN))⟩
