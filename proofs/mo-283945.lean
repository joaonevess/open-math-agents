import OMAStatements.S_mo_283945

namespace ZRC
open OMA.S_mo_283945 Polynomial Filter Topology

theorem rel_exists {α β : Type*} {r : α → β → Prop} {s : Multiset α} {t : Multiset β}
    (h : Multiset.Rel r s t) {a : α} (ha : a ∈ s) : ∃ b ∈ t, r a b := by
  classical
  rw [← Multiset.cons_erase ha, Multiset.rel_cons_left] at h
  obtain ⟨b, bs, hab, _, rfl⟩ := h
  exact ⟨b, Multiset.mem_cons_self _ _, hab⟩

theorem rel_exists' {α β : Type*} {r : α → β → Prop} {s : Multiset α} {t : Multiset β}
    (h : Multiset.Rel r s t) {b : β} (hb : b ∈ t) : ∃ a ∈ s, r a b := by
  obtain ⟨a, ha, hr⟩ := rel_exists (Multiset.rel_flip.2 h) hb
  exact ⟨a, ha, hr⟩

theorem roots_prod_lin {ι : Type} [Fintype ι] (c : ι → ℂ) :
    (∏ i, (X - C (c i))).roots = (Finset.univ : Finset ι).val.map c := by
  have := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ : Finset ι).val.map c)
  rw [Multiset.map_map] at this
  exact this

theorem part1 (ι : Type) [Fintype ι] (a b : ι → ℂ) (K : ℝ) (h : ∀ i, ‖a i‖ ≤ K) :
    RootContraction K (fun z => ∏ i, (X - C (a i * z + b i))) := by
  intro z w
  show Multiset.Rel _ (∏ i, (X - C (a i * z + b i))).roots (∏ i, (X - C (a i * w + b i))).roots
  rw [roots_prod_lin (fun i => a i * z + b i), roots_prod_lin (fun i => a i * w + b i),
    Multiset.rel_map]
  refine Multiset.rel_refl_of_refl_on fun i _ => ?_
  show dist (a i * z + b i) (a i * w + b i) ≤ K * dist z w
  rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem part2a (P : ℂ → ℂ[X]) (K : ℝ) (hK1 : K < 1)
    (hR : RootContraction K P) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ∀ u ∈ (P z).roots, ‖u‖ < ‖z‖ := by
  set M : ℝ := ((P 0).roots.map (fun v => ‖v‖)).sum with hM
  refine ⟨M / (1 - K), fun z hz u hu => ?_⟩
  obtain ⟨v, hv, hr⟩ := rel_exists (hR z 0) hu
  have hvM : ‖v‖ ≤ M := by
    refine Multiset.single_le_sum (fun x hx => ?_) _ (Multiset.mem_map_of_mem _ hv)
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg y
  have h1 : 0 < 1 - K := by linarith
  have h2 : M < (1 - K) * ‖z‖ := by
    rw [div_lt_iff₀ h1] at hz
    linarith
  have h3 : dist u 0 ≤ dist u v + dist v 0 := dist_triangle u v 0
  rw [dist_zero_right, dist_zero_right] at h3
  rw [dist_zero_right] at hr
  nlinarith

theorem part2b (P : ℂ → ℂ[X]) (K : ℝ) (hK0 : 0 ≤ K) (hK1 : K < 1) (hP : ∀ z, P z ≠ 0)
    (hR : RootContraction K P) (w : ℂ) (hw : (P w).eval w = 0) (z : ℂ) :
    ∃ x : ℕ → ℂ, x 0 = z ∧ (∀ n, x (n + 1) ∈ (P (x n)).roots) ∧ Tendsto x atTop (𝓝 w) := by
  have hwroot : w ∈ (P w).roots := (mem_roots (hP w)).2 hw
  have step : ∀ x : ℂ, ∃ u, u ∈ (P x).roots ∧ dist u w ≤ K * dist x w := fun x => by
    obtain ⟨u, hu, hr⟩ := rel_exists' (hR x w) hwroot
    exact ⟨u, hu, hr⟩
  choose f hf1 hf2 using step
  refine ⟨fun n => f^[n] z, rfl, fun n => ?_, ?_⟩
  · simpa [Function.iterate_succ_apply'] using hf1 (f^[n] z)
  · rw [tendsto_iff_dist_tendsto_zero]
    have hb : ∀ n, dist (f^[n] z) w ≤ K ^ n * dist z w := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        calc dist (f (f^[n] z)) w ≤ K * dist (f^[n] z) w := hf2 _
          _ ≤ K * (K ^ n * dist z w) := mul_le_mul_of_nonneg_left ih hK0
          _ = K ^ n * K * dist z w := by ring
    refine squeeze_zero (fun n => dist_nonneg) hb ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const (dist z w)

end ZRC

theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by
  refine ⟨fun ι _ a b K h => ZRC.part1 ι a b K h, fun P K hK0 hK1 hP hR => ?_⟩
  exact ⟨ZRC.part2a P K hK1 hR, fun w hw z => ZRC.part2b P K hK0 hK1 hP hR w hw z⟩
