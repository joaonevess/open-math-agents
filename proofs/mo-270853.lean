import OMAStatements.S_mo_270853

namespace ZVd
open OMA.S_mo_270853 Polynomial

theorem nodeValue_eq {m : ℕ} (v b : Fin m → ℂ) (hA : ∀ i j, v i = v j → b i = b j) (i : Fin m) :
    nodeValue v b (v i) = b i := by
  classical
  have h : ∃ k, v k = v i := ⟨i, rfl⟩
  unfold nodeValue
  rw [dif_pos h]
  exact hA _ _ h.choose_spec

theorem sum_coeff {m n : ℕ} (hmn : m < n) (v b : Fin m → ℂ) (hA : ∀ i j, v i = v j → b i = b j)
    (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ ∃ i, v i = z) (i : Fin m) :
    ∑ j : Fin (n + 1), v i ^ j.val * (Lagrange.interpolate s id (nodeValue v b)).coeff j.val
      = b i := by
  classical
  set P := Lagrange.interpolate s id (nodeValue v b) with hP
  have hcard : s.card ≤ m := by
    have hsub : s ⊆ (Finset.univ : Finset (Fin m)).image v := by
      intro z hz
      obtain ⟨k, hk⟩ := (hs z).1 hz
      exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
    calc s.card ≤ ((Finset.univ : Finset (Fin m)).image v).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  have hinj : Set.InjOn (id : ℂ → ℂ) (s : Set ℂ) := Set.injOn_id _
  have hdeg : P.natDegree < n + 1 := by
    by_cases h0 : P = 0
    · rw [h0]; simp
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
      refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt (nodeValue v b) hinj) ?_
      exact_mod_cast (by omega : s.card ≤ n + 1)
  have hmem : v i ∈ s := (hs _).2 ⟨i, rfl⟩
  have h1 : eval (v i) P = b i := by
    have := Lagrange.eval_interpolate_at_node (s := s) (v := (id : ℂ → ℂ)) (nodeValue v b) hinj hmem
    simpa [hP, nodeValue_eq v b hA i] using this
  rw [← h1, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range (fun j => P.coeff j * v i ^ j) (n + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end ZVd

theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  classical
  intro m n a b hmn _ v
  constructor
  · rintro ⟨x, hx⟩
    have hA : ∀ i j, v i = v j → b i = b j := by
      intro i j hij
      rw [← hx i, ← hx j, hij]
    exact ⟨hA, fun s hs i => ZVd.sum_coeff hmn v b hA s hs i⟩
  · rintro ⟨hA, hB⟩
    refine ⟨fun j => (Lagrange.interpolate (Finset.univ.image v) id (OMA.S_mo_270853.nodeValue v b)).coeff j.val, ?_⟩
    intro i
    have := hB (Finset.univ.image v) (fun z => by simp) i
    exact this
