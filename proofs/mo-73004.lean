import OMAStatements.S_mo_73004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  constructor
  · intro n hn perms
    refine ⟨fun _ => 0, fun s => ((Finset.univ.filter fun i => s i = true).card : ℝ), ?_, ?_,
      fun _ => false, fun _ => true, ?_⟩
    · intro p _ s
      rfl
    · intro p _ s
      have : (Finset.univ.filter fun i => (s ∘ p) i = true).card =
          (Finset.univ.filter fun i => s i = true).card :=
        Finset.card_equiv p (by intro i; simp)
      simp only [this]
    · refine ⟨rfl, ?_⟩
      simp
      intro h
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  · intro n
    refine ⟨fun s => ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ), ?_, ?_⟩
    · intro p hp s
      rw [Set.mem_singleton_iff] at hp
      subst hp
      simp
    · intro reps h
      have hinj : Function.Injective
          (fun s : Fin n → Bool => ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ)) := by
        intro a b hab
        have h1 : ((Fintype.equivFin (Fin n → Bool) a : ℕ)) = ((Fintype.equivFin (Fin n → Bool) b : ℕ)) :=
          Nat.cast_injective hab
        exact (Fintype.equivFin _).injective (Fin.ext h1)
      have huniv : reps = Finset.univ := by
        ext s
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨t, ht, hts⟩ := h s
        rw [hinj hts] at ht
        exact ht
      rw [huniv]
      simp
