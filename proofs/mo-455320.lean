import OMAStatements.S_mo_455320

namespace ZetaAux
open CategoryTheory Limits OMA.S_mo_455320

theorem surj_pull {T : Type → Type} [Monad T] {A B : Type} (R : A → T B)
    (h : Epi (unitPull R)) (b : B) : ∃ a : A, R a = pure b := by
  have hs : Function.Surjective (unitPull R) := (epi_iff_surjective _).1 h
  obtain ⟨p, hp⟩ := hs b
  let q := (Types.pullbackIsoPullback (TypeCat.ofHom R) (TypeCat.ofHom (pure : B → T B))).hom p
  have h1 : q.1.2 = b := by
    have := Types.pullbackIsoPullback_hom_snd (TypeCat.ofHom R) (TypeCat.ofHom (pure : B → T B)) p
    exact this.trans hp
  refine ⟨q.1.1, ?_⟩
  have h2 : R q.1.1 = pure q.1.2 := q.2
  rw [h1] at h2
  exact h2

theorem part1 (T : Type → Type) [Monad T] [LawfulMonad T] (A B : Type) (R : A → T B)
    (h : Epi (unitPull R)) : Epi (kl R) := by
  refine ⟨fun {Z} g h' w => ?_⟩
  funext b
  obtain ⟨a, ha⟩ := surj_pull R h b
  have hw := congr_fun w a
  have hw' : (R a >>= (g : B → T (Z : Type))) = (R a >>= (h' : B → T (Z : Type))) := hw
  rw [ha] at hw'
  exact ((pure_bind b (g : B → T (Z : Type))).symm.trans
    (hw'.trans (pure_bind b (h' : B → T (Z : Type)))))

theorem key_list (X : Type) (g h' : Unit → List X)
    (hw : (([(), ()] : List Unit) >>= g) = (([(), ()] : List Unit) >>= h')) : g = h' := by
  have hw2 : g () ++ g () = h' () ++ h' () := by simpa using hw
  have hlen : (g ()).length = (h' ()).length := by
    have := congrArg List.length hw2
    simp only [List.length_append] at this
    omega
  funext u
  cases u
  exact (List.append_inj hw2 hlen).1

theorem part2 : ∃ (A B : Type) (R : A → List B), Epi (kl R) ∧ ¬ Epi (unitPull R) := by
  refine ⟨Unit, Unit, fun _ => [(), ()], ?_, ?_⟩
  · refine ⟨fun {Z} g h' w => ?_⟩
    have hw := congr_fun w ()
    exact key_list (Z : Type) g h' hw
  · intro h
    obtain ⟨a, ha⟩ := surj_pull _ h ()
    simp at ha

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_455320.main :=
  ⟨fun T _ _ A B R h => ZetaAux.part1 T A B R h, ZetaAux.part2⟩
