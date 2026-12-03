import OMAStatements.S_mo_404667

open OMA.S_mo_404667

namespace ZAux

theorem infinite_of_pairing {N : Type*} (mem : N → N → Prop)
    (h : extensionalityEmptyPairing mem) : Infinite N := by
  obtain ⟨_, ⟨e, he⟩, hp⟩ := h
  choose pr hpr using hp
  let a : ℕ → N := fun n => Nat.rec (motive := fun _ => N) e (fun _ x => pr x e) n
  have as : ∀ n, a (n+1) = pr (a n) e := fun n => rfl
  have a0 : a 0 = e := rfl
  have hne : ∀ n, a (n+1) ≠ e := by
    intro n h
    have h1 : mem e (a (n+1)) := by
      rw [as]; exact (hpr _ _ _).2 (Or.inr rfl)
    rw [h] at h1
    exact he _ h1
  have inj : ∀ n m, a n = a m → n = m := by
    intro n
    induction n with
    | zero =>
      intro m h
      cases m with
      | zero => rfl
      | succ m => exact absurd h.symm (hne m)
    | succ n ih =>
      intro m h
      cases m with
      | zero => exact absurd h (hne n)
      | succ m =>
        have h' : pr (a n) e = pr (a m) e := by rw [← as, ← as]; exact h
        have h1 : mem (a n) (pr (a m) e) := by
          rw [← h']; exact (hpr _ _ _).2 (Or.inl rfl)
        have h2 : mem (a m) (pr (a n) e) := by
          rw [h']; exact (hpr _ _ _).2 (Or.inl rfl)
        have h1' := (hpr _ _ _).1 h1
        have h2' := (hpr _ _ _).1 h2
        have : a n = a m := by
          rcases h1' with h1' | h1'
          · exact h1'
          · rcases h2' with h2' | h2'
            · exact h2'.symm
            · rw [h1', h2']
        exact congrArg Nat.succ (ih m this)
  exact Infinite.of_injective a (fun n m h => inj n m h)

end ZAux

theorem OMA.solution : type_of% @OMA.S_mo_404667.main := by
  refine ⟨⟨Unit, fun _ _ => True, inferInstance, ?_⟩, fun N mem h => ZAux.infinite_of_pairing mem h⟩
  refine ⟨⟨()⟩, fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ => Subsingleton.elim _ _,
    fun x y h => absurd trivial h, fun S hS => ⟨(), fun y => ?_⟩⟩
  simp only [mereologicalOverlap]
  constructor
  · intro _
    obtain ⟨s, hs⟩ := hS
    exact ⟨s, hs, (), trivial, trivial⟩
  · intro _
    exact ⟨(), trivial, trivial⟩
