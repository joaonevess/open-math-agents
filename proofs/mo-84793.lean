import OMAStatements.S_mo_84793

namespace ZetaAux

universe u v

theorem hbt (n : ℕ) (hn : 1 ≤ n) : (⊥ : Fin (n + 1)) ≠ ⊤ := by
  intro h
  have h' : (0 : Fin (n + 1)) = Fin.last n := h
  have := congrArg Fin.val h'
  simp at this
  omega

theorem key (n : ℕ) (hn : 1 ≤ n) (X : Type u) (Y : Type v)
    (F : (X → Fin (n + 1)) → (Y → Fin (n + 1)))
    (hsup : ∀ S : Set (X → Fin (n + 1)), F (sSup S) = sSup (F '' S))
    (htop : F ⊤ = ⊤) (hinf : ∀ f g, F (f ⊓ g) = F f ⊓ F g)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))) f, F (σ ∘ f) = σ ∘ F f) :
    ∃ g : Y → X, ∀ f y, F f y = f (g y) := by
  classical
  have hb := hbt n hn
  -- constants
  have hconst : ∀ c : Fin (n + 1), F (fun _ => c) = fun _ => c := by
    intro c
    have h := hperm (Equiv.swap ⊤ c) ⊤
    have e1 : (Equiv.swap (⊤ : Fin (n + 1)) c) ∘ (⊤ : X → Fin (n + 1)) = fun _ => c := by
      funext z; simp
    rw [e1, htop] at h
    rw [h]
    funext z; simp
  let δ : X → X → Fin (n + 1) := fun x z => if z = x then ⊤ else ⊥
  -- the formula for F f y
  have hL : ∀ f y, F f y = ⨆ x, (f x ⊓ F (δ x) y) := by
    intro f y
    have hf : f = sSup (Set.range fun x => (fun _ => f x) ⊓ δ x) := by
      funext z
      rw [sSup_apply]
      apply le_antisymm
      · refine le_iSup_of_le ⟨(fun _ => f z) ⊓ δ z, ⟨z, rfl⟩⟩ ?_
        simp [δ]
      · refine iSup_le ?_
        rintro ⟨_, x, rfl⟩
        by_cases h : z = x
        · subst h; simp [δ]
        · simp [δ, h]
    have hFy : F f y = sSup (F '' Set.range fun x => (fun _ => f x) ⊓ δ x) y := by
      conv_lhs => rw [hf, hsup]
    rw [hFy, sSup_apply]
    apply le_antisymm
    · refine iSup_le ?_
      rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
      refine le_iSup_of_le x ?_
      show F ((fun _ => f x) ⊓ δ x) y ≤ f x ⊓ F (δ x) y
      rw [hinf, hconst]
      exact le_rfl
    · refine iSup_le fun x => ?_
      refine le_iSup_of_le ⟨F ((fun _ => f x) ⊓ δ x), ⟨_, ⟨x, rfl⟩, rfl⟩⟩ ?_
      show f x ⊓ F (δ x) y ≤ F ((fun _ => f x) ⊓ δ x) y
      rw [hinf, hconst]
      exact le_rfl
  have hgy : ∀ y, ∃ x0, ∀ f, F f y = f x0 := by
    intro y
    set e : X → Fin (n + 1) := fun x => F (δ x) y with he
    have hsupe : (⨆ x, e x) = ⊤ := by
      have := hL ⊤ y
      rw [htop] at this
      simpa [he] using this.symm
    have hdisj : ∀ x x', x ≠ x' → e x ⊓ e x' = ⊥ := by
      intro x x' hxx
      have h1 : δ x ⊓ δ x' = fun _ => ⊥ := by
        funext z
        by_cases h : z = x
        · have : z ≠ x' := fun h' => hxx (h.symm.trans h')
          simp [δ, h, hxx]
        · simp [δ, h]
      have := hinf (δ x) (δ x')
      rw [h1, hconst] at this
      exact (congrFun this y).symm
    have hex : ∃ x0, e x0 = ⊤ := by
      rcases isEmpty_or_nonempty X with hX | hX
      · exfalso
        rw [iSup_of_empty] at hsupe
        exact hb hsupe
      · have := Set.Nonempty.csSup_mem (Set.range_nonempty e) (Set.toFinite _)
        rw [sSup_range, hsupe] at this
        obtain ⟨x0, hx0⟩ := this
        exact ⟨x0, hx0⟩
    obtain ⟨x0, hx0⟩ := hex
    refine ⟨x0, fun f => ?_⟩
    rw [hL f y]
    apply le_antisymm
    · refine iSup_le fun x => ?_
      by_cases h : x = x0
      · subst h; exact inf_le_left
      · have hex' : e x = ⊥ := by
          have := hdisj x x0 h
          rw [hx0, inf_top_eq] at this
          exact this
        show f x ⊓ e x ≤ f x0
        rw [hex']; simp
    · refine le_iSup_of_le x0 ?_
      show f x0 ≤ f x0 ⊓ e x0
      rw [hx0]; simp
  choose g hg using hgy
  exact ⟨g, fun f y => hg y f⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_84793.main := by
  intro n hn X Y F
  constructor
  · rintro ⟨g, hg, -⟩
    have hF : ∀ f y, F f y = f (g y) := fun f y => congrFun (hg f) y
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S
      funext y
      rw [hF, sSup_apply, sSup_apply]
      apply le_antisymm
      · refine iSup_le ?_
        rintro ⟨f, hf⟩
        exact le_iSup_of_le ⟨F f, ⟨f, hf, rfl⟩⟩ (le_of_eq (hF f y).symm)
      · refine iSup_le ?_
        rintro ⟨_, f, hf, rfl⟩
        exact le_iSup_of_le ⟨f, hf⟩ (le_of_eq (hF f y))
    · funext y
      rw [hF]; rfl
    · intro f f'
      funext y
      rw [hF, Pi.inf_apply, Pi.inf_apply, hF, hF]
    · intro σ f
      funext y
      rw [hF]
      show σ (f (g y)) = σ (F f y)
      rw [hF]
  · rintro ⟨hsup, htop, hinf, hperm⟩
    classical
    obtain ⟨g, hg⟩ := ZetaAux.key n hn X Y F hsup htop hinf hperm
    refine ⟨g, fun f => funext fun y => hg f y, ?_⟩
    intro g' hg'
    funext y
    by_contra hne
    let f : X → Fin (n + 1) := fun z => if z = g y then ⊤ else ⊥
    have h1 : F f y = f (g y) := hg f y
    have h2 : F f y = f (g' y) := congrFun (hg' f) y
    have h3 : f (g' y) = ⊥ := by simp [f, hne]
    have h4 : f (g y) = ⊤ := by simp [f]
    rw [h3] at h2
    rw [h4] at h1
    exact ZetaAux.hbt n hn (h2.symm.trans h1)
