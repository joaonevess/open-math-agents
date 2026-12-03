import OMAStatements.S_mo_247822

universe u

namespace ZetaAux247

lemma no_tower (S : Type u) (h2 : 2 ≤ Cardinal.mk S) (X : ℕ → Type u)
    (hX : ∀ n, Nonempty (X n ≃ (X (n+1) → S))) : False := by
  have key : ∀ n, Cardinal.mk (X (n+1)) < Cardinal.mk (X n) := by
    intro n
    obtain ⟨e⟩ := hX n
    have h1 : Cardinal.mk (X n) = Cardinal.mk S ^ Cardinal.mk (X (n+1)) := by
      rw [Cardinal.mk_congr e]; simp
    rw [h1]
    calc Cardinal.mk (X (n+1)) < 2 ^ Cardinal.mk (X (n+1)) := Cardinal.cantor _
      _ ≤ Cardinal.mk S ^ Cardinal.mk (X (n+1)) := Cardinal.power_le_power_right h2
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ
    (r := (· < · : Cardinal.{u} → Cardinal.{u} → Prop)) (fun n => Cardinal.mk (X n))
  exact hn (key n)

end ZetaAux247

theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hS
    rw [not_subsingleton_iff_nontrivial] at hS
    have h2 : 2 ≤ Cardinal.mk S := by
      rw [← Cardinal.one_lt_iff_nontrivial] at hS
      exact Cardinal.two_le_iff_one_lt.2 hS
    exact ZetaAux247.no_tower S h2 X hX
  · intro hS
    rcases isEmpty_or_nonempty S with hE | ⟨⟨s⟩⟩
    · refine ⟨fun n => ULift (Fin (n % 2)), fun n => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h' : (n + 1) % 2 = 1 := by omega
        beta_reduce
        rw [h, h']
        have : IsEmpty (ULift (Fin 0)) := ⟨fun x => x.down.elim0⟩
        have : IsEmpty (ULift (Fin 1) → S) := ⟨fun f => hE.false (f ⟨0⟩)⟩
        exact ⟨Equiv.equivOfIsEmpty _ _⟩
      · have h' : (n + 1) % 2 = 0 := by omega
        beta_reduce
        rw [h, h']
        have : IsEmpty (ULift (Fin 0)) := ⟨fun x => x.down.elim0⟩
        exact ⟨Equiv.ofUnique _ _⟩
    · refine ⟨fun _ => PUnit, fun n => ?_⟩
      have : Subsingleton S := hS
      have : Unique S := ⟨⟨s⟩, fun a => Subsingleton.elim _ _⟩
      exact ⟨Equiv.ofUnique _ _⟩
