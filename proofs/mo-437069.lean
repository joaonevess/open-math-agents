import OMAStatements.S_mo_437069

namespace ZetaAux

open OMA.S_mo_437069 Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pred_exists (hG : G.Connected) (v w : V) (n : ℕ) (h : G.dist v w = n + 1) :
    ∃ u, G.Adj w u ∧ G.dist v u = n := by
  obtain ⟨p, hp⟩ := (hG.preconnected v w).exists_walk_length_eq_dist
  have hp' : p.reverse.length = n + 1 := by rw [SimpleGraph.Walk.length_reverse, hp, h]
  generalize hq : p.reverse = q0 at hp'
  cases q0 with
  | nil => simp at hp'
  | @cons x u' y hadj q =>
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp'
    refine ⟨u', hadj, le_antisymm ?_ ?_⟩
    · calc G.dist v u' ≤ q.reverse.length := SimpleGraph.dist_le q.reverse
        _ = n := by rw [SimpleGraph.Walk.length_reverse]; exact hp'
    · have h2 := hG.dist_triangle (u := v) (v := u') (w := w)
      have h1 : G.dist u' w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      omega

noncomputable def sph (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V := univ.filter (fun w => G.dist v w = r)

theorem mem_sph {v w : V} {r : ℕ} : w ∈ sph G v r ↔ G.dist v w = r := by
  simp [sph]

theorem card_sph_succ_succ (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V)
    (n : ℕ) : (sph G v (n + 2)).card ≤ (d - 1) * (sph G v (n + 1)).card := by
  classical
  have hsub : sph G v (n + 2) ⊆ (sph G v (n + 1)).biUnion
      (fun u => (G.neighborFinset u).filter (fun w => G.dist v w = n + 2)) := by
    intro w hw
    have hw' : G.dist v w = n + 2 := mem_sph.mp hw
    obtain ⟨u, hadj, hu⟩ := pred_exists hG v w (n + 1) hw'
    simp only [mem_biUnion, mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨u, mem_sph.mpr hu, hadj.symm, hw'⟩
  calc (sph G v (n + 2)).card
      ≤ ((sph G v (n + 1)).biUnion
          (fun u => (G.neighborFinset u).filter (fun w => G.dist v w = n + 2))).card :=
        card_le_card hsub
    _ ≤ ∑ u ∈ sph G v (n + 1),
          ((G.neighborFinset u).filter (fun w => G.dist v w = n + 2)).card := card_biUnion_le
    _ ≤ ∑ u ∈ sph G v (n + 1), (d - 1) := by
        apply sum_le_sum
        intro u hu
        have hu' : G.dist v u = n + 1 := mem_sph.mp hu
        obtain ⟨x, hx, hxd⟩ := pred_exists hG v u n hu'
        have hsub2 : (G.neighborFinset u).filter (fun w => G.dist v w = n + 2) ⊆
            (G.neighborFinset u).erase x := by
          intro w hw
          simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
          rw [mem_erase, SimpleGraph.mem_neighborFinset]
          refine ⟨?_, hw.1⟩
          rintro rfl
          omega
        calc _ ≤ ((G.neighborFinset u).erase x).card := card_le_card hsub2
          _ = d - 1 := by
            rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx),
              SimpleGraph.card_neighborFinset_eq_degree, hd u]
    _ = (d - 1) * (sph G v (n + 1)).card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem card_sph_one {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) : (sph G v 1).card ≤ d := by
  have hsub : sph G v 1 ⊆ G.neighborFinset v := by
    intro w hw
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (SimpleGraph.dist_eq_one_iff_adj.mp (mem_sph.mp hw))
  calc _ ≤ (G.neighborFinset v).card := card_le_card hsub
    _ = d := by rw [SimpleGraph.card_neighborFinset_eq_degree, hd v]

theorem card_sph_zero (hG : G.Connected) (v : V) : (sph G v 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have h1 := ((hG.preconnected v a).dist_eq_zero_iff).mp (mem_sph.mp ha)
  have h2 := ((hG.preconnected v b).dist_eq_zero_iff).mp (mem_sph.mp hb)
  exact h1.symm.trans h2

theorem card_sph_succ (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) (n : ℕ) :
    (sph G v (n + 1)).card ≤ d * (d - 1) ^ n := by
  induction n with
  | zero => simpa using card_sph_one hd v
  | succ n ih =>
    calc (sph G v (n + 1 + 1)).card ≤ (d - 1) * (sph G v (n + 1)).card :=
          card_sph_succ_succ hG hd v n
      _ ≤ (d - 1) * (d * (d - 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = d * (d - 1) ^ (n + 1) := by ring

theorem ball_card (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) (r : ℕ) :
    (reachedVertices G v r).card ≤ 1 + d * ∑ i ∈ range r, (d - 1) ^ i := by
  classical
  have hsub : reachedVertices G v r ⊆ (range (r + 1)).biUnion (sph G v) := by
    intro w hw
    simp only [reachedVertices, mem_filter, mem_univ, true_and] at hw
    simp only [mem_biUnion, mem_range]
    exact ⟨G.dist v w, by omega, mem_sph.mpr rfl⟩
  calc (reachedVertices G v r).card ≤ ((range (r + 1)).biUnion (sph G v)).card :=
        card_le_card hsub
    _ ≤ ∑ i ∈ range (r + 1), (sph G v i).card := card_biUnion_le
    _ = ∑ i ∈ range r, (sph G v (i + 1)).card + (sph G v 0).card := sum_range_succ' _ _
    _ ≤ ∑ i ∈ range r, d * (d - 1) ^ i + 1 :=
        add_le_add (sum_le_sum fun i _ => card_sph_succ hG hd v i) (card_sph_zero hG v)
    _ = 1 + d * ∑ i ∈ range r, (d - 1) ^ i := by rw [← mul_sum]; ring

theorem geom (k : ℕ) (r : ℕ) : (k + 1) * ∑ i ∈ range r, (k + 2) ^ i + 1 = (k + 2) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    calc (k + 1) * (∑ i ∈ range r, (k + 2) ^ i + (k + 2) ^ r) + 1
        = ((k + 1) * ∑ i ∈ range r, (k + 2) ^ i + 1) + (k + 1) * (k + 2) ^ r := by ring
      _ = (k + 2) ^ r + (k + 1) * (k + 2) ^ r := by rw [ih]
      _ = (k + 2) ^ r * (k + 2) := by ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
  intro V _ G _ hG d hd v r
  refine ⟨ZetaAux.ball_card hG hd v r, ?_⟩
  intro l M p hl hdl hlr hcard
  subst hdl
  have hb := ZetaAux.ball_card hG hd v r
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  have hg := ZetaAux.geom k r
  have e1 : k + 2 + 1 - 1 = k + 2 := by omega
  rw [e1] at hb
  generalize hS : ∑ i ∈ Finset.range r, (k + 2) ^ i = S at hb hg
  have hkS : 0 ≤ k * S := Nat.zero_le _
  have h3 : (OMA.S_mo_437069.reachedVertices G v r).card ≤ 3 * M := by
    nlinarith [hb, hg, hlr, hkS]
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [hcard] at hV ⊢
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hV
    · exact h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hV
    · exact h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have h3r : ((OMA.S_mo_437069.reachedVertices G v r).card : ℝ) ≤ 3 * M := by exact_mod_cast h3
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((OMA.S_mo_437069.reachedVertices G v r).card : ℝ) * (M * p) ≤ 3 * M * (M * p) :=
        mul_le_mul_of_nonneg_right h3r (by positivity)
    _ = 3 * (M ^ 2 * p) := by ring
