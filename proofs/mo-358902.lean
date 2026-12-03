import OMAStatements.S_mo_358902

namespace ZetaAux
open OMA.S_mo_358902

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma even_of_col (C : G.Coloring (Fin 2)) :
    ∀ {u v : V} (w : G.Walk u v), (C u = C v ↔ Even w.length) := by
  intro u v w
  induction w with
  | nil => simp
  | cons h w ih =>
    rename_i a b c
    have hne : C a ≠ C b := C.valid h
    have key : ∀ x y z : Fin 2, x ≠ y → (x = z ↔ ¬ y = z) := by decide
    rw [key _ _ (C c) hne, ih, SimpleGraph.Walk.length_cons, Nat.even_add_one]

lemma edge_antisym (a b x y : V) : edgeChain a b x y = - edgeChain a b y x := by
  have e1 : (y = a ∧ x = b) ↔ (x = b ∧ y = a) := and_comm
  have e2 : (y = b ∧ x = a) ↔ (x = a ∧ y = b) := and_comm
  simp only [edgeChain, e1, e2]
  ring

lemma edge_support {a b x y : V} (h : G.Adj a b) (hxy : ¬ G.Adj x y) : edgeChain a b x y = 0 := by
  unfold edgeChain
  have h1 : ¬ (x = a ∧ y = b) := by
    rintro ⟨rfl, rfl⟩
    exact hxy h
  have h2 : ¬ (x = b ∧ y = a) := by
    rintro ⟨rfl, rfl⟩
    exact hxy h.symm
  simp [h1, h2]

lemma walkChain_chain {u v : V} (w : G.Walk u v) : IsOneChain G (walkChain w) := by
  induction w with
  | nil => exact ⟨fun _ _ _ => rfl, fun _ _ => by simp [walkChain]⟩
  | cons h w ih =>
    refine ⟨fun x y hxy => ?_, fun x y => ?_⟩
    · simp only [walkChain]
      rw [edge_support h hxy, ih.1 x y hxy]
      simp
    · simp only [walkChain]
      rw [edge_antisym _ _ x y, ih.2 x y]
      ring

lemma edge_sum (a b v : V) :
    ∑ u : V, edgeChain a b u v = (if v = b then 1 else 0) - (if v = a then 1 else 0) := by
  unfold edgeChain
  rw [Finset.sum_sub_distrib]
  congr 1
  · by_cases hv : v = b
    · simp [hv]
    · simp [hv]
  · by_cases hv : v = a
    · simp [hv]
    · simp [hv]

lemma walk_bdry {s t : V} (w : G.Walk s t) (v : V) :
    ∑ u : V, walkChain w u v = (if v = t then 1 else 0) - (if v = s then 1 else 0) := by
  induction w with
  | nil => simp [walkChain]
  | cons h w ih =>
    simp only [walkChain, Finset.sum_add_distrib]
    rw [edge_sum, ih]
    ring

noncomputable def idx (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

noncomputable def Lfun (c : V → V → ℤ) : ℤ := ∑ u : V, ∑ v : V, if idx u < idx v then c u v else 0

lemma Lfun_add (c d : V → V → ℤ) : Lfun (fun u v => c u v + d u v) = Lfun c + Lfun d := by
  unfold Lfun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

lemma Lfun_smul (k : ℤ) (c : V → V → ℤ) : Lfun (fun u v => k * c u v) = k * Lfun c := by
  unfold Lfun
  simp only [Finset.mul_sum, mul_ite, mul_zero]

noncomputable def Lhom : (V → V → ℤ) →+ ℤ := AddMonoidHom.mk' Lfun (fun c d => Lfun_add c d)

lemma sum_pt (g : V → V → ℤ) (a b : V) :
    ∑ u : V, ∑ v : V, (if u = a ∧ v = b then g u v else 0) = g a b := by
  simp [ite_and, Finset.sum_ite_eq']

lemma L_edge (a b : V) : Lfun (fun x y => edgeChain a b x y) =
    (if idx a < idx b then 1 else 0) - (if idx b < idx a then 1 else 0) := by
  have h : ∀ u v : V, (if idx u < idx v then edgeChain a b u v else 0) =
      (if u = a ∧ v = b then (if idx u < idx v then (1 : ℤ) else 0) else 0)
      - (if u = b ∧ v = a then (if idx u < idx v then (1 : ℤ) else 0) else 0) := by
    intro u v
    unfold edgeChain
    by_cases hP : idx u < idx v
    · simp only [hP, if_true]
    · simp only [hP, if_false]
      simp
  unfold Lfun
  simp only [h, Finset.sum_sub_distrib]
  rw [sum_pt (fun u v => if idx u < idx v then (1 : ℤ) else 0) a b,
    sum_pt (fun u v => if idx u < idx v then (1 : ℤ) else 0) b a]

lemma L_walk {s t : V} (w : G.Walk s t) : (2 : ℤ) ∣ Lfun (walkChain w) - w.length := by
  induction w with
  | nil => simp [walkChain, Lfun]
  | cons h w ih =>
    rename_i a b c
    have e : walkChain (SimpleGraph.Walk.cons h w) =
        fun x y => edgeChain a b x y + walkChain w x y := rfl
    rw [e, Lfun_add, L_edge, SimpleGraph.Walk.length_cons]
    have hne : idx a ≠ idx b := by
      intro heq
      have : (Fintype.equivFin V a) = (Fintype.equivFin V b) := Fin.ext heq
      exact h.ne ((Fintype.equivFin V).injective this)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ¬ idx b < idx a := not_lt_of_gt hlt
      simp only [hlt, this, if_true, if_false]
      push_cast
      obtain ⟨k, hk⟩ := ih
      exact ⟨k, by linarith⟩
    · have : ¬ idx a < idx b := not_lt_of_gt hgt
      simp only [hgt, this, if_true, if_false]
      push_cast
      obtain ⟨k, hk⟩ := ih
      exact ⟨k - 1, by linarith⟩

lemma colorable_of_closed_even (hev : ∀ (u : V) (w : G.Walk u u), Even w.length) :
    G.Colorable 2 := by
  classical
  let rep : V → V := fun v => (G.connectedComponentMk v).out
  have hrep : ∀ v, G.Reachable (rep v) v := fun v =>
    SimpleGraph.ConnectedComponent.eq.mp (Quot.out_eq (G.connectedComponentMk v))
  have hrepadj : ∀ {u v : V}, G.Adj u v → rep u = rep v := by
    intro u v h
    simp only [rep]
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h]
  have key1 : ∀ (r v : V) (w1 w2 : G.Walk r v), (Even w1.length ↔ Even w2.length) := by
    intro r v w1 w2
    have h := hev r (w1.append w2.reverse)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, Nat.even_add] at h
    exact h
  let col : V → Fin 2 := fun v => if Even (hrep v).some.length then 0 else 1
  have hcol : ∀ u, col u = 0 ↔ Even (hrep u).some.length := by
    intro u
    simp only [col]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩
  have col_spec : ∀ (u r : V) (hr : rep u = r) (w : G.Walk r u), (col u = 0 ↔ Even w.length) := by
    intro u r hr w
    subst hr
    exact (hcol u).trans (key1 _ _ _ _)
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v h
  have hr : rep u = rep v := hrepadj h
  have hru : G.Reachable (rep v) u := by
    rw [← hr]
    exact hrep u
  obtain ⟨w1⟩ := hru
  have h1 := col_spec u (rep v) hr w1
  have h2 := col_spec v (rep v) rfl (w1.concat h)
  rw [SimpleGraph.Walk.length_concat, Nat.even_add_one] at h2
  intro heq
  rw [heq] at h1
  tauto

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_358902.main := by
  intro V F _ _ _ G faceBase faceCycle _ hH1
  constructor
  · rintro ⟨C⟩ f
    exact (ZetaAux.even_of_col C (faceCycle f)).mp rfl
  · intro hface
    apply ZetaAux.colorable_of_closed_even
    intro u w
    obtain ⟨α, hα⟩ := hH1 (OMA.S_mo_358902.walkChain w) (ZetaAux.walkChain_chain w) (fun v => by
        have := ZetaAux.walk_bdry w v
        simpa [OMA.S_mo_358902.bdry1] using this)
    have hsum : OMA.S_mo_358902.walkChain w = ∑ f : F,
        (fun x y => α f * OMA.S_mo_358902.walkChain (faceCycle f) x y) := by
      funext x y
      rw [hα x y]
      simp [Finset.sum_apply]
    have h1 : ZetaAux.Lfun (OMA.S_mo_358902.walkChain w) =
        ∑ f : F, α f * ZetaAux.Lfun (OMA.S_mo_358902.walkChain (faceCycle f)) := by
      have := map_sum (ZetaAux.Lhom (V := V))
        (fun f : F => (fun x y => α f * OMA.S_mo_358902.walkChain (faceCycle f) x y)) Finset.univ
      rw [← hsum] at this
      have hL : ∀ c, ZetaAux.Lhom (V := V) c = ZetaAux.Lfun c := fun c => rfl
      simp only [hL, ZetaAux.Lfun_smul] at this
      exact this
    have h2 : (2 : ℤ) ∣ ZetaAux.Lfun (OMA.S_mo_358902.walkChain w) := by
      rw [h1]
      refine Finset.dvd_sum fun f _ => Dvd.dvd.mul_left ?_ _
      have hf := ZetaAux.L_walk (faceCycle f)
      have hl : (2 : ℤ) ∣ ((faceCycle f).length : ℤ) := by
        obtain ⟨k, hk⟩ := hface f
        exact ⟨k, by omega⟩
      have := dvd_add hf hl
      simpa using this
    have h3 := ZetaAux.L_walk w
    have h4 : (2 : ℤ) ∣ (w.length : ℤ) := by
      have := dvd_sub h2 h3
      simpa using this
    obtain ⟨k, hk⟩ := h4
    exact ⟨k.toNat, by omega⟩
