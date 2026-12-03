import OMAStatements.S_mo_486368

namespace ZetaSnake
open OMA.S_mo_486368

instance (x y : Cell) : Decidable (Adjacent x y) := by unfold Adjacent; infer_instance

def cellAt (k : ℕ) : Cell :=
  (Fin.ofNat 15 (k / 17), Fin.ofNat 17 (if (k / 17) % 2 = 0 then k % 17 else 16 - k % 17))

def ps : List Cell := (List.range 252).map fun k => cellAt (k + 3)

set_option maxRecDepth 100000 in
lemma hch : List.IsChain Adjacent (cellAt 2 :: ps) := by decide

set_option maxRecDepth 100000 in
lemma hnd : (ps.reverse ++ [cellAt 2, cellAt 1, cellAt 0]).Nodup := by decide


lemma move_len {s t : State} (h : Move s t) : t.1.length ≤ s.1.length + 1 := by
  cases h with
  | eat adj free spawn => simp
  | advance adj noApple free => simp [List.length_dropLast]

lemma runs_len {n : ℕ} {s t : State} (h : Runs n s t) : t.1.length ≤ s.1.length + n := by
  induction h with
  | nil s => simp
  | cons hm _ ih =>
    have := move_len hm
    omega

lemma runs_eat : ∀ (ps : List Cell) (x : Cell) (tail : List Cell),
    List.IsChain Adjacent (x :: ps) → (ps.reverse ++ x :: tail).Nodup →
    ps.length + tail.length + 1 = 255 →
    Runs ps.length (x :: tail, ps.head?) (ps.reverse ++ x :: tail, none) := by
  intro ps
  induction ps with
  | nil => intro x tail _ _ _; simpa using Runs.nil _
  | cons a rest ih =>
    intro x tail hch hnd hlen
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hadj, hch'⟩ := hch
    have e : (a :: rest).reverse ++ x :: tail = rest.reverse ++ a :: x :: tail := by simp
    rw [e] at hnd
    have hfree : a ∉ x :: tail := by
      have := List.nodup_append.mp hnd
      exact (List.nodup_cons.mp this.2.1).1
    have hlen' : rest.length + (x :: tail).length + 1 = 255 := by simp at hlen ⊢; omega
    have hrun := ih a (x :: tail) hch' hnd hlen'
    have hspawn : AppleFor (a :: x :: tail) rest.head? := by
      cases rest with
      | nil => left; refine ⟨?_, rfl⟩; simp at hlen ⊢; omega
      | cons b rest' =>
        right
        refine ⟨b, rfl, ?_⟩
        have := List.nodup_append.mp hnd
        intro hb
        exact this.2.2 b (by simp) b hb rfl
    have hm : Move (x :: tail, (a :: rest).head?) (a :: x :: tail, rest.head?) :=
      Move.eat hadj hfree hspawn
    rw [e]
    exact Runs.cons hm hrun


lemma ps_len : ps.length = 252 := by simp [ps]

lemma ps_head : ps.head? = some (cellAt 3) := by decide

lemma wins : WinsIn 252 := by
  refine ⟨([cellAt 2, cellAt 1, cellAt 0], some (cellAt 3)),
    (ps.reverse ++ [cellAt 2, cellAt 1, cellAt 0], none), ?_, ?_, hnd, ?_⟩
  · refine ⟨cellAt 2, cellAt 1, cellAt 0, rfl, by decide, by decide, by decide, ?_⟩
    right
    exact ⟨cellAt 3, rfl, by decide⟩
  · have h := runs_eat ps (cellAt 2) [cellAt 1, cellAt 0] hch hnd (by simp [ps_len])
    rw [ps_head, ps_len] at h
    exact h
  · simp [ps_len]

end ZetaSnake

theorem OMA.solution : type_of% @OMA.S_mo_486368.main := by
  refine ⟨ZetaSnake.wins, ?_⟩
  intro n hn
  obtain ⟨s, t, ⟨x, y, z, hs1, -⟩, hr, -, hlen⟩ := hn
  have := ZetaSnake.runs_len hr
  rw [hs1, hlen] at this
  simp at this
  omega
