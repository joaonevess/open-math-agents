import OMAStatements.S_mo_218258

namespace ZetaLay
open OMA.S_mo_218258

lemma potential {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (v0 : V) (hf0 : f v0 = 0)
    (hlip : ∀ a b, G.Adj a b → f b ≤ f a + 1)
    (hdesc : ∀ w, w ≠ v0 → ∃ u, G.Adj u w ∧ f u + 1 = f w) :
    ∀ w, G.Reachable v0 w ∧ G.edist v0 w = f w := by
  have lower : ∀ (a b : V) (p : G.Walk a b), f b ≤ f a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      have := hlip _ _ h
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have upper : ∀ n w, f w = n → ∃ p : G.Walk v0 w, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have : w = v0 := by
        by_contra hne
        obtain ⟨u, _, hu⟩ := hdesc w hne
        omega
      subst this
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ n ih =>
      intro w hw
      have hne : w ≠ v0 := by
        rintro rfl; omega
      obtain ⟨u, hadj, hu⟩ := hdesc w hne
      obtain ⟨p, hp⟩ := ih u (by omega)
      exact ⟨p.concat hadj, by simp [hp]⟩
  intro w
  obtain ⟨p, hp⟩ := upper (f w) w rfl
  refine ⟨⟨p⟩, le_antisymm ?_ ?_⟩
  · calc G.edist v0 w ≤ p.length := SimpleGraph.edist_le p
      _ = f w := by rw [hp]
  · unfold SimpleGraph.edist
    apply le_iInf
    intro q
    have := lower v0 w q
    rw [hf0] at this
    exact_mod_cast (by omega : f w ≤ q.length)

def gr (E : List (ℕ × ℕ)) : SimpleGraph (Fin 8) where
  Adj a b := a ≠ b ∧ (E.contains (a.val, b.val) || E.contains (b.val, a.val)) = true
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Bool.or_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (E : List (ℕ × ℕ)) : DecidableRel (gr E).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ (E.contains (a.val, b.val) || E.contains (b.val, a.val)) = true))

def EG : List (ℕ × ℕ) := [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]
def EH : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,7),(3,7),(3,6),(4,5),(5,6),(6,7)]
def fG : Fin 8 → ℕ := fun w => [0,1,1,2,1,2,2,3].getD w.val 0
def fH : Fin 8 → ℕ := fun w => [0,1,1,1,2,2,2,2].getD w.val 0

lemma deg (E : List (ℕ × ℕ)) (hE : ∀ v : Fin 8, (Finset.univ.filter (fun w => (gr E).Adj v w)).card = 3) (v : Fin 8) :
    ((gr E).neighborSet v).ncard = 3 := by
  have : (gr E).neighborSet v = ↑(Finset.univ.filter (fun w => (gr E).Adj v w)) := by
    ext w; simp
  rw [this, Set.ncard_coe_finset]
  exact hE v

lemma layer (E : List (ℕ × ℕ)) (f : Fin 8 → ℕ) (h : ∀ w, (gr E).edist 0 w = f w) (k : ℕ) :
    layerSize (gr E) 0 k = (Finset.univ.filter (fun w => f w = k)).card := by
  unfold layerSize
  have : {w | (gr E).edist 0 w = (k : ℕ∞)} = ↑(Finset.univ.filter (fun w => f w = k)) := by
    ext w; simp [h w]
  rw [this, Set.ncard_coe_finset]

lemma conn (E : List (ℕ × ℕ)) (h : ∀ w, (gr E).Reachable 0 w) : (gr E).Connected := by
  have : Nonempty (Fin 8) := ⟨0⟩
  refine ⟨fun u v => ?_⟩
  exact (h u).symm.trans (h v)

lemma potG : ∀ w, (gr EG).Reachable 0 w ∧ (gr EG).edist 0 w = fG w :=
  potential (gr EG) fG 0 (by decide) (by decide) (by decide)

lemma potH : ∀ w, (gr EH).Reachable 0 w ∧ (gr EH).edist 0 w = fH w :=
  potential (gr EH) fH 0 (by decide) (by decide) (by decide)

lemma bound (E : List (ℕ × ℕ)) (f : Fin 8 → ℕ) (m : ℕ) (hf : ∀ w, f w < 4)
    (h : ∀ w, (gr E).edist 0 w = f w)
    (hk : ∀ k < 4, (Finset.univ.filter (fun w => f w = k)).card ≤ m) (k : ℕ) :
    layerSize (gr E) 0 k ≤ m := by
  rw [layer E f h]
  by_cases hk4 : k < 4
  · exact hk k hk4
  · have : Finset.univ.filter (fun w => f w = k) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := hf w
      omega
    rw [this]; simp

lemma fG_lt : ∀ w, fG w < 4 := by decide
lemma fH_lt : ∀ w, fH w < 4 := by decide

end ZetaLay

theorem OMA.solution : type_of% @OMA.S_mo_218258.main := by
  refine ⟨ZetaLay.gr ZetaLay.EG, ZetaLay.gr ZetaLay.EH,
    ZetaLay.conn _ (fun w => (ZetaLay.potG w).1), ZetaLay.conn _ (fun w => (ZetaLay.potH w).1),
    ZetaLay.deg _ (by decide), ZetaLay.deg _ (by decide), ?_, ?_, ?_, ?_⟩
  · rw [ZetaLay.layer _ _ (fun w => (ZetaLay.potG w).2)]; decide
  · rw [ZetaLay.layer _ _ (fun w => (ZetaLay.potH w).2)]; decide
  · exact ZetaLay.bound _ _ 3 ZetaLay.fG_lt (fun w => (ZetaLay.potG w).2) (by decide)
  · exact ZetaLay.bound _ _ 4 ZetaLay.fH_lt (fun w => (ZetaLay.potH w).2) (by decide)
