import OMAStatements.S_mo_349626


namespace ZA349626
open OMA.S_mo_349626 Filter Topology

noncomputable def rr (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma rr_pos (n : ℕ) : 0 < rr n := by
  unfold rr
  have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have := n.cast_nonneg (α := ℝ)
    linarith
  linarith

lemma rr_lt_one (n : ℕ) : rr n < 1 := by
  unfold rr
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

lemma rr_mono (n : ℕ) : rr n ≤ rr (n + 1) := by
  unfold rr
  push_cast
  have : 1 / ((n : ℝ) + 1 + 2) ≤ 1 / ((n : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma mem_disk (r : ℝ) (p : ℝ × ℝ) : p ∈ circleDisk r r ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 2 * r * p.1 := by
  show (p.1 - r) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ↔ _
  constructor <;> intro h <;> nlinarith

lemma nest (n : ℕ) : circleDisk (rr n) (rr n) ⊆ circleDisk (rr (n + 1)) (rr (n + 1)) := by
  intro p hp
  rw [mem_disk] at hp ⊢
  have hr := rr_pos n
  have hm := rr_mono n
  have hx : 0 ≤ p.1 := by
    by_contra hx
    replace hx := not_le.mp hx
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  nlinarith

lemma exists_n (s : ℝ) (hs : s < 1) : ∃ n : ℕ, s ≤ rr n := by
  have h1s : 0 < 1 - s := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - s))
  refine ⟨n, ?_⟩
  unfold rr
  have hn' : 1 / (1 - s) < (n : ℝ) + 2 := by linarith [n.cast_nonneg (α := ℝ)]
  rw [div_lt_iff₀ h1s] at hn'
  have : 1 / ((n : ℝ) + 2) ≤ 1 - s := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end ZA349626

open ZA349626 OMA.S_mo_349626 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro h
  have hW := h rr rr rr_pos nest
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ ⋃ n, circleDisk (rr n) (rr n) :=
    Set.mem_iUnion.mpr ⟨0, by rw [mem_disk]; simp⟩
  obtain ⟨K, hKc, hKn⟩ := hW.exists_compact_mem_nhds ⟨((0 : ℝ), (0 : ℝ)), h0⟩
  rw [mem_nhds_subtype] at hKn
  obtain ⟨u, hu, huK⟩ := hKn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  set a : ℝ := min 1 (ε ^ 2 / 4) with ha
  have hapos : 0 < a := lt_min one_pos (by positivity)
  have hale : a ≤ 1 := min_le_left _ _
  have ha2 : a ≤ ε ^ 2 / 4 := min_le_right _ _
  set b : ℝ := Real.sqrt (2 * a - a ^ 2) with hb
  have hb2 : b ^ 2 = 2 * a - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hq : a ^ 2 + b ^ 2 = 2 * a := by rw [hb2]; ring
  have hae : a < ε := by
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith
  have hbe : b < ε := by
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith
  have hmem : ∀ s : ℝ, 0 < s → s < 1 → (s • (a, b) : ℝ × ℝ) ∈ u := by
    intro s hs0 hs1
    apply hball
    show dist (s • ((a, b) : ℝ × ℝ)) (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) < ε
    rw [Prod.mk_zero_zero, dist_zero_right, Prod.norm_def]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs]
    rw [max_lt_iff]
    constructor
    · rw [abs_of_nonneg (by positivity)]; nlinarith
    · rw [abs_of_nonneg (by positivity)]; nlinarith
  have hUmem : ∀ s : ℝ, 0 < s → s < 1 → (s • (a, b) : ℝ × ℝ) ∈ ⋃ n, circleDisk (rr n) (rr n) := by
    intro s hs0 hs1
    obtain ⟨n, hn⟩ := exists_n s hs1
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [mem_disk]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have e : (s * a) ^ 2 + (s * b) ^ 2 = 2 * s ^ 2 * a := by
      calc (s * a) ^ 2 + (s * b) ^ 2 = s ^ 2 * (a ^ 2 + b ^ 2) := by ring
        _ = 2 * s ^ 2 * a := by rw [hq]; ring
    rw [e]
    have : 0 ≤ s * a * (rr n - s) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hqU : ((a, b) : ℝ × ℝ) ∉ ⋃ n, circleDisk (rr n) (rr n) := by
    intro hm
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hm
    rw [mem_disk] at hn
    simp only at hn
    have := rr_lt_one n
    nlinarith [mul_pos hapos (sub_pos.mpr this)]
  have hclosed : IsClosed (Subtype.val '' K) := (hKc.image continuous_subtype_val).isClosed
  have hlim : Tendsto (fun s : ℝ => s • ((a, b) : ℝ × ℝ)) (𝓝[<] 1)
      (𝓝 ((1 : ℝ) • ((a, b) : ℝ × ℝ))) :=
    ((continuous_id.smul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), (s • ((a, b) : ℝ × ℝ)) ∈ Subtype.val '' K := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have hz : (⟨s • ((a, b) : ℝ × ℝ), hUmem s hs.1 hs.2⟩ :
        ↥(⋃ n, circleDisk (rr n) (rr n))) ∈ K := huK (hmem s hs.1 hs.2)
    exact ⟨_, hz, rfl⟩
  have hfin := hclosed.mem_of_tendsto hlim hev
  rw [one_smul] at hfin
  obtain ⟨z, _, hz⟩ := hfin
  exact hqU (hz ▸ z.2)
