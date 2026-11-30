import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

namespace A7VT

open Equiv

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Graph automorphisms as a subgroup of the permutations of the vertices. -/
def autGroup (G : SimpleGraph V) : Subgroup (Perm V) where
  carrier := {σ | ∀ a b, G.Adj (σ a) (σ b) ↔ G.Adj a b}
  mul_mem' := by
    intro σ τ hσ hτ a b
    simp only [Set.mem_ofPred_eq] at *
    rw [Perm.mul_apply, Perm.mul_apply, hσ, hτ]
  one_mem' := by
    intro a b
    simp
  inv_mem' := by
    intro σ hσ a b
    simp only [Set.mem_ofPred_eq] at *
    rw [← hσ]
    simp

lemma walk_chain (G : SimpleGraph V) (τ : Perm V) (v : V)
    (hadj : ∀ i : ℕ, G.Adj ((τ ^ i) v) ((τ ^ (i + 1)) v)) :
    ∀ n : ℕ, ∃ p : G.Walk v ((τ ^ n) v),
      p.support = (List.range (n + 1)).map (fun i => (τ ^ i) v) := by
  intro n
  induction n with
  | zero => exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.concat (hadj n), ?_⟩
    rw [SimpleGraph.Walk.support_concat, hp, List.range_succ (n := n + 1), List.map_append]
    simp

end A7VT

open A7VT Equiv in
theorem OMA.solution :
    OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H1 := by
  intro V _ _ G h3 hp hconn hvt
  classical
  have hfact : Fact (Fintype.card V).Prime := ⟨hp⟩
  let H := autGroup G
  have hex : ∃ v w : V, G.Adj v w := by
    obtain ⟨u⟩ := hconn.nonempty
    obtain ⟨u', hu'⟩ : ∃ u', u' ≠ u := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨q⟩ := hconn.preconnected u u'
    obtain ⟨z, hz⟩ :=
      OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.exists_adj_of_walk
        q (Ne.symm hu')
    exact ⟨u, z, hz⟩
  obtain ⟨v, w, hvw⟩ := hex
  have horbit : MulAction.orbit H v = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨f, hf⟩ := hvt v x
    exact ⟨⟨f.toEquiv, fun a b => f.map_rel_iff⟩, hf⟩
  have hdvd : Fintype.card V ∣ Nat.card H := by
    have h1 := MulAction.index_stabilizer H v
    rw [horbit, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    rw [← h1]
    exact Subgroup.index_dvd_card _
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := H) (Fintype.card V) hdvd
  have hσ1 : orderOf (σ : Perm V) = Fintype.card V := (Subgroup.orderOf_coe σ).trans hσ
  have hσ2 : (σ : Perm V).IsCycle := Perm.isCycle_of_prime_order'' hp hσ1
  have hσ3 : (σ : Perm V).support = Finset.univ :=
    Finset.eq_univ_of_card _ (hσ2.orderOf.symm.trans hσ1)
  have hmov : ∀ x, (σ : Perm V) x ≠ x := fun x =>
    Perm.mem_support.mp (hσ3 ▸ Finset.mem_univ x)
  obtain ⟨j, hj⟩ := hσ2.exists_pow_eq (hmov v) (hmov w)
  set τ : Perm V := (σ : Perm V) ^ j with hτdef
  have hτH : τ ∈ H := H.pow_mem σ.2 j
  have hτv : τ v = w := hj
  have hτ1 : τ ≠ 1 := by
    intro h
    apply hvw.ne
    rw [← hτv, h]
    rfl
  have hτp : τ ^ Fintype.card V = 1 := by
    rw [hτdef, ← pow_mul, mul_comm, pow_mul, ← hσ1, pow_orderOf_eq_one, one_pow]
  have hτord : orderOf τ = Fintype.card V := by
    have hd := orderOf_dvd_of_pow_eq_one hτp
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hτ1
    · exact h
  have hτc : τ.IsCycle := Perm.isCycle_of_prime_order'' hp hτord
  have hτs : τ.support = Finset.univ :=
    Finset.eq_univ_of_card _ (hτc.orderOf.symm.trans hτord)
  have hτmov : ∀ x, τ x ≠ x := fun x => Perm.mem_support.mp (hτs ▸ Finset.mem_univ x)
  have hfree : ∀ m, 0 < m → m < Fintype.card V → ∀ x, (τ ^ m) x ≠ x := by
    intro m hm hmp x hx
    have h1 : τ ^ m = 1 := hτc.pow_eq_one_iff.mpr ⟨x, hτmov x, hx⟩
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hτord] at h2
    have := Nat.le_of_dvd hm h2
    omega
  have hadj : ∀ i : ℕ, G.Adj ((τ ^ i) v) ((τ ^ (i + 1)) v) := by
    intro i
    have hm : ∀ a b, G.Adj ((τ ^ i) a) ((τ ^ i) b) ↔ G.Adj a b := H.pow_mem hτH i
    rw [pow_succ, Perm.mul_apply, hτv]
    exact (hm v w).mpr hvw
  obtain ⟨q, hq⟩ := walk_chain G τ v hadj (Fintype.card V - 1)
  refine ⟨v, (τ ^ (Fintype.card V - 1)) v, q, ?_⟩
  have hnodup : ((List.range (Fintype.card V - 1 + 1)).map (fun i => (τ ^ i) v)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy hxy
    simp only [List.mem_range] at hx hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · apply hfree (y - x) (by omega) (by omega) ((τ ^ x) v)
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h.le]
      exact hxy.symm
    · apply hfree (x - y) (by omega) (by omega) ((τ ^ y) v)
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h.le]
      exact hxy
  intro a
  have hmem : a ∈ (List.range (Fintype.card V - 1 + 1)).map (fun i => (τ ^ i) v) := by
    have hcard := List.toFinset_card_of_nodup hnodup
    rw [List.length_map, List.length_range] at hcard
    have huniv :
        ((List.range (Fintype.card V - 1 + 1)).map (fun i => (τ ^ i) v)).toFinset =
          Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard]; omega)
    rw [← List.mem_toFinset, huniv]
    exact Finset.mem_univ a
  rw [hq]
  exact List.count_eq_one_of_mem hnodup hmem
