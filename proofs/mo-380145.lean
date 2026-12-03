import OMAStatements.S_mo_380145

open OMA.S_mo_380145

namespace ZetaAux

lemma za_append {α β γ : Type} (f : Option α → Option β → γ) (x1 x2 : List α) (y1 y2 : List β)
    (h : x1.length = y1.length) :
    List.zipWithAll f (x1 ++ x2) (y1 ++ y2) =
      List.zipWithAll f x1 y1 ++ List.zipWithAll f x2 y2 := by
  induction x1 generalizing y1 with
  | nil =>
    cases y1 with
    | nil => simp
    | cons _ _ => simp at h
  | cons a x1 ih =>
    cases y1 with
    | nil => simp at h
    | cons b y1 =>
      simp only [List.cons_append, List.zipWithAll_cons_cons]
      rw [ih y1 (by simpa using h)]

lemma power_pos (pos neg : Letter) (n : ℕ) : power pos neg (n : ℤ) = List.replicate n pos := by
  simp [power]

lemma power_neg (pos neg : Letter) (n : ℕ) : power pos neg (-(n : ℤ)) = List.replicate n neg := by
  rcases n with _ | n
  · simp [power]
  · have h1 : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
    simp only [power, Int.natAbs_neg, Int.natAbs_natCast, if_neg h1]

def A (n : ℕ) : List Letter := [Letter.one] ++ List.replicate n Letter.a
def B (n : ℕ) : List Letter := [Letter.one] ++ List.replicate n Letter.b
def Tu (n : ℕ) : List Letter := List.replicate n Letter.b ++ [Letter.one]
def Tv (n : ℕ) : List Letter := List.replicate n Letter.a ++ [Letter.one]

lemma nf_eq (n' n : ℕ) : normalForm (n' : ℤ) (n : ℤ) = A n' ++ Tu n := by
  simp [normalForm, power_pos, A, Tu]

lemma inv_eq (n' n : ℕ) : inverseWord (normalForm (-(n : ℤ)) (-(n' : ℤ))) = B n' ++ Tv n := by
  simp [normalForm, power_neg, inverseWord, B, Tv, List.reverse_replicate,
    List.map_replicate, Letter.inv]

lemma val_u (n' n : ℕ) : wordValue (A n' ++ Tu n) = ((n' : ℤ), (n : ℤ)) := by
  simp [wordValue, A, Tu, Letter.value]

lemma val_v (n' n : ℕ) : wordValue (B n' ++ Tv n) = ((n : ℤ), (n' : ℤ)) := by
  simp [wordValue, B, Tv, Letter.value]

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  rintro ⟨L, _, hnf, hinv, hM⟩
  obtain ⟨σ, hσ, M, hMacc⟩ := hM Letter.one
  have : Finite σ := Finite.of_fintype σ
  let P : ℕ → List (Option Letter × Option Letter) := fun n =>
    convolution (ZetaAux.A n) (ZetaAux.B n)
  let T : ℕ → List (Option Letter × Option Letter) := fun n =>
    convolution (ZetaAux.Tu n) (ZetaAux.Tv n)
  obtain ⟨n, n', hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => M.evalFrom M.start (P n))
  have hlen : ∀ k, (ZetaAux.A k).length = (ZetaAux.B k).length := by
    intro k; simp [ZetaAux.A, ZetaAux.B]
  have hconv : ∀ k k', convolution (ZetaAux.A k ++ ZetaAux.Tu k') (ZetaAux.B k ++ ZetaAux.Tv k')
      = P k ++ T k' := by
    intro k k'
    exact ZetaAux.za_append _ _ _ _ _ (hlen k)
  -- the pair (n, n) is accepted
  have hacc : convolution (ZetaAux.A n ++ ZetaAux.Tu n) (ZetaAux.B n ++ ZetaAux.Tv n) ∈ M.accepts := by
    rw [hMacc]
    refine ⟨?_, ?_, ?_⟩
    · rw [← ZetaAux.nf_eq]; exact hnf _ _
    · rw [← ZetaAux.inv_eq]; exact hinv _ (hnf _ _)
    · rw [ZetaAux.val_u, ZetaAux.val_v]; simp [Letter.value]
  -- the mixed pair (n', n) is accepted too
  have hacc' : convolution (ZetaAux.A n' ++ ZetaAux.Tu n) (ZetaAux.B n' ++ ZetaAux.Tv n) ∈ M.accepts := by
    rw [hconv] at hacc ⊢
    rw [DFA.mem_accepts] at hacc ⊢
    unfold DFA.eval at hacc ⊢
    rw [DFA.evalFrom_of_append] at hacc ⊢
    have hst' : M.evalFrom M.start (P n') = M.evalFrom M.start (P n) := hst.symm
    rw [hst']
    exact hacc
  rw [hMacc] at hacc'
  obtain ⟨_, _, h3⟩ := hacc'
  rw [ZetaAux.val_u, ZetaAux.val_v] at h3
  simp [Letter.value] at h3
  omega
